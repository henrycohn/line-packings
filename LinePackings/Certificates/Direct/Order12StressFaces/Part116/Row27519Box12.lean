module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27519_12_start : Option (Grid 12) := box27519_12_startRows.map Grid.ofRows
private theorem box27519_12_start_eq : (some (angleStart row27519Pattern row27519Cuts (208221114021707, 208590549928640))) = box27519_12_start := by decide +kernel

private def box27519_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_start.bind (run row27519Orientation.signs 12 0x9174a784a184718484a1438181a4a18484a1a18484a1a481))).map Grid.toRows)
private def box27519_12_gram0_run0 : Option (Grid 12) := box27519_12_gram0_run0Rows.map Grid.ofRows
private theorem box27519_12_gram0_run0_eq : (box27519_12_start.bind (run row27519Orientation.signs 12 0x9174a784a184718484a1438181a4a18484a1a18484a1a481)) = box27519_12_gram0_run0 := by decide +kernel

private theorem box27519_12_gram0_run : box27519_12_start.bind (run row27519Orientation.signs 12 0x9174a784a184718484a1438181a4a18484a1a18484a1a481) = box27519_12_gram0_run0 :=
  box27519_12_gram0_run0_eq

private def box27519_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram0_run0 0 0 5 9 (-97889502842581) false).map Grid.toRows)
private def box27519_12_gram0_left : Option (Grid 12) := box27519_12_gram0_leftRows.map Grid.ofRows
private theorem box27519_12_gram0_left_eq : splitChild? row27519Orientation.signs box27519_12_gram0_run0 0 0 5 9 (-97889502842581) false = box27519_12_gram0_left := by decide +kernel

private def box27519_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram0_run0 0 0 5 9 (-97889502842581) true).map Grid.toRows)
private def box27519_12_gram0_right : Option (Grid 12) := box27519_12_gram0_rightRows.map Grid.ofRows
private theorem box27519_12_gram0_right_eq : splitChild? row27519Orientation.signs box27519_12_gram0_run0 0 0 5 9 (-97889502842581) true = box27519_12_gram0_right := by decide +kernel

private def box27519_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153))).map Grid.toRows)
private def box27519_12_gram1_run0 : Option (Grid 12) := box27519_12_gram1_run0Rows.map Grid.ofRows
private theorem box27519_12_gram1_run0_eq : (box27519_12_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153)) = box27519_12_gram1_run0 := by decide +kernel

private theorem box27519_12_gram1_run : box27519_12_gram0_left.bind (run row27519Orientation.signs 6 0x609496714031439571949153) = box27519_12_gram1_run0 :=
  box27519_12_gram1_run0_eq

private def box27519_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram1_run0 0 0 1 9 (110184325513383) false).map Grid.toRows)
private def box27519_12_gram1_left : Option (Grid 12) := box27519_12_gram1_leftRows.map Grid.ofRows
private theorem box27519_12_gram1_left_eq : splitChild? row27519Orientation.signs box27519_12_gram1_run0 0 0 1 9 (110184325513383) false = box27519_12_gram1_left := by decide +kernel

private def box27519_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram1_run0 0 0 1 9 (110184325513383) true).map Grid.toRows)
private def box27519_12_gram1_right : Option (Grid 12) := box27519_12_gram1_rightRows.map Grid.ofRows
private theorem box27519_12_gram1_right_eq : splitChild? row27519Orientation.signs box27519_12_gram1_run0 0 0 1 9 (110184325513383) true = box27519_12_gram1_right := by decide +kernel

private def box27519_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram1_left.bind (run row27519Orientation.signs 28 0x76107194619471849174976481936072706284a1769170919671984176207194609471848193607270627691709196719841903160212160))).map Grid.toRows)
private def box27519_12_gram2_run0 : Option (Grid 12) := box27519_12_gram2_run0Rows.map Grid.ofRows
private theorem box27519_12_gram2_run0_eq : (box27519_12_gram1_left.bind (run row27519Orientation.signs 28 0x76107194619471849174976481936072706284a1769170919671984176207194609471848193607270627691709196719841903160212160)) = box27519_12_gram2_run0 := by decide +kernel

private theorem box27519_12_gram2_run : box27519_12_gram1_left.bind (run row27519Orientation.signs 28 0x76107194619471849174976481936072706284a1769170919671984176207194609471848193607270627691709196719841903160212160) = box27519_12_gram2_run0 :=
  box27519_12_gram2_run0_eq

def box27519_12_gram2 : Tree 12 := .close 28 0x76107194619471849174976481936072706284a1769170919671984176207194609471848193607270627691709196719841903160212160
private theorem box27519_12_gram2_checked : box27519_12_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_12_gram2_run (by decide +kernel)

private def box27519_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram1_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_12_gram3_run0 : Option (Grid 12) := box27519_12_gram3_run0Rows.map Grid.ofRows
private theorem box27519_12_gram3_run0_eq : (box27519_12_gram1_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_12_gram3_run0 := by decide +kernel

private theorem box27519_12_gram3_run : box27519_12_gram1_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_12_gram3_run0 :=
  box27519_12_gram3_run0_eq

def box27519_12_gram3 : Tree 12 := .close 1 0x9051
private theorem box27519_12_gram3_checked : box27519_12_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27519_12_gram3_run (by decide +kernel)

def box27519_12_gram1 : Tree 12 := .split 6 0x609496714031439571949153 1 9 (110184325513383) box27519_12_gram2 box27519_12_gram3
private theorem box27519_12_gram1_checked : box27519_12_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_12_gram1_run box27519_12_gram1_left_eq box27519_12_gram1_right_eq box27519_12_gram2_checked box27519_12_gram3_checked

private def box27519_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram0_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_12_gram4_run0 : Option (Grid 12) := box27519_12_gram4_run0Rows.map Grid.ofRows
private theorem box27519_12_gram4_run0_eq : (box27519_12_gram0_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_12_gram4_run0 := by decide +kernel

private theorem box27519_12_gram4_run : box27519_12_gram0_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_12_gram4_run0 :=
  box27519_12_gram4_run0_eq

private def box27519_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram4_run0 0 0 1 9 (136425735353853) false).map Grid.toRows)
private def box27519_12_gram4_left : Option (Grid 12) := box27519_12_gram4_leftRows.map Grid.ofRows
private theorem box27519_12_gram4_left_eq : splitChild? row27519Orientation.signs box27519_12_gram4_run0 0 0 1 9 (136425735353853) false = box27519_12_gram4_left := by decide +kernel

private def box27519_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram4_run0 0 0 1 9 (136425735353853) true).map Grid.toRows)
private def box27519_12_gram4_right : Option (Grid 12) := box27519_12_gram4_rightRows.map Grid.ofRows
private theorem box27519_12_gram4_right_eq : splitChild? row27519Orientation.signs box27519_12_gram4_run0 0 0 1 9 (136425735353853) true = box27519_12_gram4_right := by decide +kernel

private def box27519_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram4_left.bind (run row27519Orientation.signs 13 0x2130321032702160706276a1a6b9609496718271403171944391))).map Grid.toRows)
private def box27519_12_gram5_run0 : Option (Grid 12) := box27519_12_gram5_run0Rows.map Grid.ofRows
private theorem box27519_12_gram5_run0_eq : (box27519_12_gram4_left.bind (run row27519Orientation.signs 13 0x2130321032702160706276a1a6b9609496718271403171944391)) = box27519_12_gram5_run0 := by decide +kernel

private theorem box27519_12_gram5_run : box27519_12_gram4_left.bind (run row27519Orientation.signs 13 0x2130321032702160706276a1a6b9609496718271403171944391) = box27519_12_gram5_run0 :=
  box27519_12_gram5_run0_eq

private def box27519_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram5_run0 0 0 5 9 (-62238832163520) false).map Grid.toRows)
private def box27519_12_gram5_left : Option (Grid 12) := box27519_12_gram5_leftRows.map Grid.ofRows
private theorem box27519_12_gram5_left_eq : splitChild? row27519Orientation.signs box27519_12_gram5_run0 0 0 5 9 (-62238832163520) false = box27519_12_gram5_left := by decide +kernel

private def box27519_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram5_run0 0 0 5 9 (-62238832163520) true).map Grid.toRows)
private def box27519_12_gram5_right : Option (Grid 12) := box27519_12_gram5_rightRows.map Grid.ofRows
private theorem box27519_12_gram5_right_eq : splitChild? row27519Orientation.signs box27519_12_gram5_run0 0 0 5 9 (-62238832163520) true = box27519_12_gram5_right := by decide +kernel

private def box27519_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram5_left.bind (run row27519Orientation.signs 4 0x6021321021303210))).map Grid.toRows)
private def box27519_12_gram6_run0 : Option (Grid 12) := box27519_12_gram6_run0Rows.map Grid.ofRows
private theorem box27519_12_gram6_run0_eq : (box27519_12_gram5_left.bind (run row27519Orientation.signs 4 0x6021321021303210)) = box27519_12_gram6_run0 := by decide +kernel

private theorem box27519_12_gram6_run : box27519_12_gram5_left.bind (run row27519Orientation.signs 4 0x6021321021303210) = box27519_12_gram6_run0 :=
  box27519_12_gram6_run0_eq

private def box27519_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram6_run0 0 0 1 9 (104596630355711) false).map Grid.toRows)
private def box27519_12_gram6_left : Option (Grid 12) := box27519_12_gram6_leftRows.map Grid.ofRows
private theorem box27519_12_gram6_left_eq : splitChild? row27519Orientation.signs box27519_12_gram6_run0 0 0 1 9 (104596630355711) false = box27519_12_gram6_left := by decide +kernel

private def box27519_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram6_run0 0 0 1 9 (104596630355711) true).map Grid.toRows)
private def box27519_12_gram6_right : Option (Grid 12) := box27519_12_gram6_rightRows.map Grid.ofRows
private theorem box27519_12_gram6_right_eq : splitChild? row27519Orientation.signs box27519_12_gram6_run0 0 0 1 9 (104596630355711) true = box27519_12_gram6_right := by decide +kernel

private def box27519_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram6_left.bind (run row27519Orientation.signs 14 0x97417190917097107184849381937062769143919841983190317190))).map Grid.toRows)
private def box27519_12_gram7_run0 : Option (Grid 12) := box27519_12_gram7_run0Rows.map Grid.ofRows
private theorem box27519_12_gram7_run0_eq : (box27519_12_gram6_left.bind (run row27519Orientation.signs 14 0x97417190917097107184849381937062769143919841983190317190)) = box27519_12_gram7_run0 := by decide +kernel

private theorem box27519_12_gram7_run : box27519_12_gram6_left.bind (run row27519Orientation.signs 14 0x97417190917097107184849381937062769143919841983190317190) = box27519_12_gram7_run0 :=
  box27519_12_gram7_run0_eq

def box27519_12_gram7 : Tree 12 := .close 14 0x97417190917097107184849381937062769143919841983190317190
private theorem box27519_12_gram7_checked : box27519_12_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27519_12_gram7_run (by decide +kernel)

private def box27519_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram6_right.bind (run row27519Orientation.signs 32 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261963132702130a6b96372706286a176a1a67173419631719032706120a6b9609486726372706276a1a78196717341403171906120a6b963946094439196719031))).map Grid.toRows)
private def box27519_12_gram8_run0 : Option (Grid 12) := box27519_12_gram8_run0Rows.map Grid.ofRows
private theorem box27519_12_gram8_run0_eq : (box27519_12_gram6_right.bind (run row27519Orientation.signs 32 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261963132702130a6b96372706286a176a1a67173419631719032706120a6b9609486726372706276a1a78196717341403171906120a6b963946094439196719031)) = box27519_12_gram8_run0 := by decide +kernel

private def box27519_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram8_run0.bind (run row27519Orientation.signs 17 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261))).map Grid.toRows)
private def box27519_12_gram8_run32 : Option (Grid 12) := box27519_12_gram8_run32Rows.map Grid.ofRows
private theorem box27519_12_gram8_run32_eq : (box27519_12_gram8_run0.bind (run row27519Orientation.signs 17 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261)) = box27519_12_gram8_run32 := by decide +kernel

private theorem box27519_12_gram8_run : box27519_12_gram6_right.bind (run row27519Orientation.signs 49 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261963132702130a6b96372706286a176a1a67173419631719032706120a6b9609486726372706276a1a78196717341403171906120a6b963946094439196719031) = box27519_12_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 17 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261963132702130a6b96372706286a176a1a67173419631719032706120a6b9609486726372706276a1a78196717341403171906120a6b963946094439196719031 box27519_12_gram8_run0_eq (box27519_12_gram8_run32_eq)

def box27519_12_gram8 : Tree 12 := .close 49 0x87a2a76276a1a271a761a261826186217621719021303210a6b9a28786a486a18261963132702130a6b96372706286a176a1a67173419631719032706120a6b9609486726372706276a1a78196717341403171906120a6b963946094439196719031
private theorem box27519_12_gram8_checked : box27519_12_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27519_12_gram8_run (by decide +kernel)

def box27519_12_gram6 : Tree 12 := .split 4 0x6021321021303210 1 9 (104596630355711) box27519_12_gram7 box27519_12_gram8
private theorem box27519_12_gram6_checked : box27519_12_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27519_12_gram6_run box27519_12_gram6_left_eq box27519_12_gram6_right_eq box27519_12_gram7_checked box27519_12_gram8_checked

private def box27519_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram5_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_12_gram9_run0 : Option (Grid 12) := box27519_12_gram9_run0Rows.map Grid.ofRows
private theorem box27519_12_gram9_run0_eq : (box27519_12_gram5_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_12_gram9_run0 := by decide +kernel

private theorem box27519_12_gram9_run : box27519_12_gram5_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_12_gram9_run0 :=
  box27519_12_gram9_run0_eq

def box27519_12_gram9 : Tree 12 := .close 1 0xba95
private theorem box27519_12_gram9_checked : box27519_12_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_12_gram9_run (by decide +kernel)

def box27519_12_gram5 : Tree 12 := .split 13 0x2130321032702160706276a1a6b9609496718271403171944391 5 9 (-62238832163520) box27519_12_gram6 box27519_12_gram9
private theorem box27519_12_gram5_checked : box27519_12_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27519_12_gram5_run box27519_12_gram5_left_eq box27519_12_gram5_right_eq box27519_12_gram6_checked box27519_12_gram9_checked

private def box27519_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram4_right.bind (run row27519Orientation.signs 19 0x7062b8a176a1619491a471a4a784a76476a1a48186412160a6b9b8a96094b19396b198a1ba91))).map Grid.toRows)
private def box27519_12_gram10_run0 : Option (Grid 12) := box27519_12_gram10_run0Rows.map Grid.ofRows
private theorem box27519_12_gram10_run0_eq : (box27519_12_gram4_right.bind (run row27519Orientation.signs 19 0x7062b8a176a1619491a471a4a784a76476a1a48186412160a6b9b8a96094b19396b198a1ba91)) = box27519_12_gram10_run0 := by decide +kernel

private theorem box27519_12_gram10_run : box27519_12_gram4_right.bind (run row27519Orientation.signs 19 0x7062b8a176a1619491a471a4a784a76476a1a48186412160a6b9b8a96094b19396b198a1ba91) = box27519_12_gram10_run0 :=
  box27519_12_gram10_run0_eq

private def box27519_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram10_run0 0 0 5 9 (-63552945044585) false).map Grid.toRows)
private def box27519_12_gram10_left : Option (Grid 12) := box27519_12_gram10_leftRows.map Grid.ofRows
private theorem box27519_12_gram10_left_eq : splitChild? row27519Orientation.signs box27519_12_gram10_run0 0 0 5 9 (-63552945044585) false = box27519_12_gram10_left := by decide +kernel

private def box27519_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_12_gram10_run0 0 0 5 9 (-63552945044585) true).map Grid.toRows)
private def box27519_12_gram10_right : Option (Grid 12) := box27519_12_gram10_rightRows.map Grid.ofRows
private theorem box27519_12_gram10_right_eq : splitChild? row27519Orientation.signs box27519_12_gram10_run0 0 0 5 9 (-63552945044585) true = box27519_12_gram10_right := by decide +kernel

private def box27519_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram10_left.bind (run row27519Orientation.signs 17 0xa48686a4a6848672a6b186b182b1b8a1b281b26121303210b1956194819391533270))).map Grid.toRows)
private def box27519_12_gram11_run0 : Option (Grid 12) := box27519_12_gram11_run0Rows.map Grid.ofRows
private theorem box27519_12_gram11_run0_eq : (box27519_12_gram10_left.bind (run row27519Orientation.signs 17 0xa48686a4a6848672a6b186b182b1b8a1b281b26121303210b1956194819391533270)) = box27519_12_gram11_run0 := by decide +kernel

private theorem box27519_12_gram11_run : box27519_12_gram10_left.bind (run row27519Orientation.signs 17 0xa48686a4a6848672a6b186b182b1b8a1b281b26121303210b1956194819391533270) = box27519_12_gram11_run0 :=
  box27519_12_gram11_run0_eq

def box27519_12_gram11 : Tree 12 := .close 17 0xa48686a4a6848672a6b186b182b1b8a1b281b26121303210b1956194819391533270
private theorem box27519_12_gram11_checked : box27519_12_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27519_12_gram11_run (by decide +kernel)

private def box27519_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_12_gram10_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_12_gram12_run0 : Option (Grid 12) := box27519_12_gram12_run0Rows.map Grid.ofRows
private theorem box27519_12_gram12_run0_eq : (box27519_12_gram10_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_12_gram12_run0 := by decide +kernel

private theorem box27519_12_gram12_run : box27519_12_gram10_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_12_gram12_run0 :=
  box27519_12_gram12_run0_eq

def box27519_12_gram12 : Tree 12 := .close 1 0xba95
private theorem box27519_12_gram12_checked : box27519_12_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_12_gram12_run (by decide +kernel)

def box27519_12_gram10 : Tree 12 := .split 19 0x7062b8a176a1619491a471a4a784a76476a1a48186412160a6b9b8a96094b19396b198a1ba91 5 9 (-63552945044585) box27519_12_gram11 box27519_12_gram12
private theorem box27519_12_gram10_checked : box27519_12_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27519_12_gram10_run box27519_12_gram10_left_eq box27519_12_gram10_right_eq box27519_12_gram11_checked box27519_12_gram12_checked

def box27519_12_gram4 : Tree 12 := .split 1 0xba95 1 9 (136425735353853) box27519_12_gram5 box27519_12_gram10
private theorem box27519_12_gram4_checked : box27519_12_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_12_gram4_run box27519_12_gram4_left_eq box27519_12_gram4_right_eq box27519_12_gram5_checked box27519_12_gram10_checked

def box27519_12_gram0 : Tree 12 := .split 12 0x9174a784a184718484a1438181a4a18484a1a18484a1a481 5 9 (-97889502842581) box27519_12_gram1 box27519_12_gram4
private theorem box27519_12_gram0_checked : box27519_12_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_12_start = true :=
  Tree.checkToFrom_split_eq box27519_12_gram0_run box27519_12_gram0_left_eq box27519_12_gram0_right_eq box27519_12_gram1_checked box27519_12_gram4_checked

def box27519_12 : CoherenceTree 12 := .box box27519_12_gram0

theorem box27519_12_checked : box27519_12.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27519_12_gram0)
    box27519_12_start_eq box27519_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
