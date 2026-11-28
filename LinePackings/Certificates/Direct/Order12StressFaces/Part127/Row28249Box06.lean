module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box28249_6_start : Option (Grid 12) := box28249_6_startRows.map Grid.ofRows
private theorem box28249_6_start_eq : (some (angleStart row28249Pattern row28249Cuts (206004498580110, 206373934487043))) = box28249_6_start := by decide +kernel

private def box28249_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_start.bind (run row28249Orientation.signs 6 0x6390a083a273953190318230))).map Grid.toRows)
private def box28249_6_gram0_run0 : Option (Grid 12) := box28249_6_gram0_run0Rows.map Grid.ofRows
private theorem box28249_6_gram0_run0_eq : (box28249_6_start.bind (run row28249Orientation.signs 6 0x6390a083a273953190318230)) = box28249_6_gram0_run0 := by decide +kernel

private theorem box28249_6_gram0_run : box28249_6_start.bind (run row28249Orientation.signs 6 0x6390a083a273953190318230) = box28249_6_gram0_run0 :=
  box28249_6_gram0_run0_eq

private def box28249_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram0_run0 0 0 0 10 (-84232451501141) false).map Grid.toRows)
private def box28249_6_gram0_left : Option (Grid 12) := box28249_6_gram0_leftRows.map Grid.ofRows
private theorem box28249_6_gram0_left_eq : splitChild? row28249Orientation.signs box28249_6_gram0_run0 0 0 0 10 (-84232451501141) false = box28249_6_gram0_left := by decide +kernel

private def box28249_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram0_run0 0 0 0 10 (-84232451501141) true).map Grid.toRows)
private def box28249_6_gram0_right : Option (Grid 12) := box28249_6_gram0_rightRows.map Grid.ofRows
private theorem box28249_6_gram0_right_eq : splitChild? row28249Orientation.signs box28249_6_gram0_run0 0 0 0 10 (-84232451501141) true = box28249_6_gram0_right := by decide +kernel

private def box28249_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a981a190))).map Grid.toRows)
private def box28249_6_gram1_run0 : Option (Grid 12) := box28249_6_gram1_run0Rows.map Grid.ofRows
private theorem box28249_6_gram1_run0_eq : (box28249_6_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a981a190)) = box28249_6_gram1_run0 := by decide +kernel

private theorem box28249_6_gram1_run : box28249_6_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a981a190) = box28249_6_gram1_run0 :=
  box28249_6_gram1_run0_eq

private def box28249_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram1_run0 0 0 0 7 (79199230906519) false).map Grid.toRows)
private def box28249_6_gram1_left : Option (Grid 12) := box28249_6_gram1_leftRows.map Grid.ofRows
private theorem box28249_6_gram1_left_eq : splitChild? row28249Orientation.signs box28249_6_gram1_run0 0 0 0 7 (79199230906519) false = box28249_6_gram1_left := by decide +kernel

private def box28249_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram1_run0 0 0 0 7 (79199230906519) true).map Grid.toRows)
private def box28249_6_gram1_right : Option (Grid 12) := box28249_6_gram1_rightRows.map Grid.ofRows
private theorem box28249_6_gram1_right_eq : splitChild? row28249Orientation.signs box28249_6_gram1_run0 0 0 0 7 (79199230906519) true = box28249_6_gram1_right := by decide +kernel

private def box28249_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram1_left.bind (run row28249Orientation.signs 16 0x70a880a78793a091a97197407340714070a88793a95395717190974071407130))).map Grid.toRows)
private def box28249_6_gram2_run0 : Option (Grid 12) := box28249_6_gram2_run0Rows.map Grid.ofRows
private theorem box28249_6_gram2_run0_eq : (box28249_6_gram1_left.bind (run row28249Orientation.signs 16 0x70a880a78793a091a97197407340714070a88793a95395717190974071407130)) = box28249_6_gram2_run0 := by decide +kernel

private theorem box28249_6_gram2_run : box28249_6_gram1_left.bind (run row28249Orientation.signs 16 0x70a880a78793a091a97197407340714070a88793a95395717190974071407130) = box28249_6_gram2_run0 :=
  box28249_6_gram2_run0_eq

def box28249_6_gram2 : Tree 12 := .close 16 0x70a880a78793a091a97197407340714070a88793a95395717190974071407130
private theorem box28249_6_gram2_checked : box28249_6_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram2_run (by decide +kernel)

private def box28249_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram1_right.bind (run row28249Orientation.signs 3 0x703232707032))).map Grid.toRows)
private def box28249_6_gram3_run0 : Option (Grid 12) := box28249_6_gram3_run0Rows.map Grid.ofRows
private theorem box28249_6_gram3_run0_eq : (box28249_6_gram1_right.bind (run row28249Orientation.signs 3 0x703232707032)) = box28249_6_gram3_run0 := by decide +kernel

private theorem box28249_6_gram3_run : box28249_6_gram1_right.bind (run row28249Orientation.signs 3 0x703232707032) = box28249_6_gram3_run0 :=
  box28249_6_gram3_run0_eq

private def box28249_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram3_run0 0 0 0 10 (-135519619241375) false).map Grid.toRows)
private def box28249_6_gram3_left : Option (Grid 12) := box28249_6_gram3_leftRows.map Grid.ofRows
private theorem box28249_6_gram3_left_eq : splitChild? row28249Orientation.signs box28249_6_gram3_run0 0 0 0 10 (-135519619241375) false = box28249_6_gram3_left := by decide +kernel

private def box28249_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram3_run0 0 0 0 10 (-135519619241375) true).map Grid.toRows)
private def box28249_6_gram3_right : Option (Grid 12) := box28249_6_gram3_rightRows.map Grid.ofRows
private theorem box28249_6_gram3_right_eq : splitChild? row28249Orientation.signs box28249_6_gram3_run0 0 0 0 10 (-135519619241375) true = box28249_6_gram3_right := by decide +kernel

private def box28249_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram3_left.bind (run row28249Orientation.signs 4 0xa190a981a190a940))).map Grid.toRows)
private def box28249_6_gram4_run0 : Option (Grid 12) := box28249_6_gram4_run0Rows.map Grid.ofRows
private theorem box28249_6_gram4_run0_eq : (box28249_6_gram3_left.bind (run row28249Orientation.signs 4 0xa190a981a190a940)) = box28249_6_gram4_run0 := by decide +kernel

private theorem box28249_6_gram4_run : box28249_6_gram3_left.bind (run row28249Orientation.signs 4 0xa190a981a190a940) = box28249_6_gram4_run0 :=
  box28249_6_gram4_run0_eq

private def box28249_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram4_run0 0 0 0 7 (107907714086619) false).map Grid.toRows)
private def box28249_6_gram4_left : Option (Grid 12) := box28249_6_gram4_leftRows.map Grid.ofRows
private theorem box28249_6_gram4_left_eq : splitChild? row28249Orientation.signs box28249_6_gram4_run0 0 0 0 7 (107907714086619) false = box28249_6_gram4_left := by decide +kernel

private def box28249_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram4_run0 0 0 0 7 (107907714086619) true).map Grid.toRows)
private def box28249_6_gram4_right : Option (Grid 12) := box28249_6_gram4_rightRows.map Grid.ofRows
private theorem box28249_6_gram4_right_eq : splitChild? row28249Orientation.signs box28249_6_gram4_run0 0 0 0 7 (107907714086619) true = box28249_6_gram4_right := by decide +kernel

private def box28249_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram4_left.bind (run row28249Orientation.signs 7 0x97a1a981a1907190a97097407140))).map Grid.toRows)
private def box28249_6_gram5_run0 : Option (Grid 12) := box28249_6_gram5_run0Rows.map Grid.ofRows
private theorem box28249_6_gram5_run0_eq : (box28249_6_gram4_left.bind (run row28249Orientation.signs 7 0x97a1a981a1907190a97097407140)) = box28249_6_gram5_run0 := by decide +kernel

private theorem box28249_6_gram5_run : box28249_6_gram4_left.bind (run row28249Orientation.signs 7 0x97a1a981a1907190a97097407140) = box28249_6_gram5_run0 :=
  box28249_6_gram5_run0_eq

def box28249_6_gram5 : Tree 12 := .close 7 0x97a1a981a1907190a97097407140
private theorem box28249_6_gram5_checked : box28249_6_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram5_run (by decide +kernel)

private def box28249_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram4_right.bind (run row28249Orientation.signs 32 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971a19098407340324021304210428771848273217380739743703287a1a9714231a190a97032707340213071849743703287a1a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_6_gram6_run0 : Option (Grid 12) := box28249_6_gram6_run0Rows.map Grid.ofRows
private theorem box28249_6_gram6_run0_eq : (box28249_6_gram4_right.bind (run row28249Orientation.signs 32 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971a19098407340324021304210428771848273217380739743703287a1a9714231a190a97032707340213071849743703287a1a091a97187a03270974071407320)) = box28249_6_gram6_run0 := by decide +kernel

private def box28249_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram6_run0.bind (run row28249Orientation.signs 32 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971))).map Grid.toRows)
private def box28249_6_gram6_run32 : Option (Grid 12) := box28249_6_gram6_run32Rows.map Grid.ofRows
private theorem box28249_6_gram6_run32_eq : (box28249_6_gram6_run0.bind (run row28249Orientation.signs 32 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971)) = box28249_6_gram6_run32 := by decide +kernel

private def box28249_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram6_run32.bind (run row28249Orientation.signs 9 0x873287a17321a190a9709740714021402130))).map Grid.toRows)
private def box28249_6_gram6_run64 : Option (Grid 12) := box28249_6_gram6_run64Rows.map Grid.ofRows
private theorem box28249_6_gram6_run64_eq : (box28249_6_gram6_run32.bind (run row28249Orientation.signs 9 0x873287a17321a190a9709740714021402130)) = box28249_6_gram6_run64 := by decide +kernel

private theorem box28249_6_gram6_run : box28249_6_gram4_right.bind (run row28249Orientation.signs 73 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971a19098407340324021304210428771848273217380739743703287a1a9714231a190a97032707340213071849743703287a1a091a97187a03270974071407320) = box28249_6_gram6_run64 :=
  run_from_eq row28249Orientation.signs 32 41 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971a19098407340324021304210428771848273217380739743703287a1a9714231a190a97032707340213071849743703287a1a091a97187a03270974071407320 box28249_6_gram6_run0_eq (run_from_eq row28249Orientation.signs 32 9 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971 box28249_6_gram6_run32_eq (box28249_6_gram6_run64_eq))

def box28249_6_gram6 : Tree 12 := .close 73 0x873287a17321a190a970974071402140213071203210428770947184849397838273817387327132703287a1a19098407340214081302130421032104287718484938173217380737132703287a1a091a971a19098407340324021304210428771848273217380739743703287a1a9714231a190a97032707340213071849743703287a1a091a97187a03270974071407320
private theorem box28249_6_gram6_checked : box28249_6_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_6_gram6_run (by decide +kernel)

def box28249_6_gram4 : Tree 12 := .split 4 0xa190a981a190a940 0 7 (107907714086619) box28249_6_gram5 box28249_6_gram6
private theorem box28249_6_gram4_checked : box28249_6_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_6_gram4_run box28249_6_gram4_left_eq box28249_6_gram4_right_eq box28249_6_gram5_checked box28249_6_gram6_checked

private theorem box28249_6_gram7_run : box28249_6_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_6_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_6_gram3_right

private def box28249_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram3_right 0 0 0 7 (107907714086619) false).map Grid.toRows)
private def box28249_6_gram7_left : Option (Grid 12) := box28249_6_gram7_leftRows.map Grid.ofRows
private theorem box28249_6_gram7_left_eq : splitChild? row28249Orientation.signs box28249_6_gram3_right 0 0 0 7 (107907714086619) false = box28249_6_gram7_left := by decide +kernel

private def box28249_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram3_right 0 0 0 7 (107907714086619) true).map Grid.toRows)
private def box28249_6_gram7_right : Option (Grid 12) := box28249_6_gram7_rightRows.map Grid.ofRows
private theorem box28249_6_gram7_right_eq : splitChild? row28249Orientation.signs box28249_6_gram3_right 0 0 0 7 (107907714086619) true = box28249_6_gram7_right := by decide +kernel

private def box28249_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram7_left.bind (run row28249Orientation.signs 10 0x30a880a7a3878793a08387a0a390a97097407340))).map Grid.toRows)
private def box28249_6_gram8_run0 : Option (Grid 12) := box28249_6_gram8_run0Rows.map Grid.ofRows
private theorem box28249_6_gram8_run0_eq : (box28249_6_gram7_left.bind (run row28249Orientation.signs 10 0x30a880a7a3878793a08387a0a390a97097407340)) = box28249_6_gram8_run0 := by decide +kernel

private theorem box28249_6_gram8_run : box28249_6_gram7_left.bind (run row28249Orientation.signs 10 0x30a880a7a3878793a08387a0a390a97097407340) = box28249_6_gram8_run0 :=
  box28249_6_gram8_run0_eq

def box28249_6_gram8 : Tree 12 := .close 10 0x30a880a7a3878793a08387a0a390a97097407340
private theorem box28249_6_gram8_checked : box28249_6_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram8_run (by decide +kernel)

private def box28249_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram7_right.bind (run row28249Orientation.signs 8 0x97437340703232707340703232707320))).map Grid.toRows)
private def box28249_6_gram9_run0 : Option (Grid 12) := box28249_6_gram9_run0Rows.map Grid.ofRows
private theorem box28249_6_gram9_run0_eq : (box28249_6_gram7_right.bind (run row28249Orientation.signs 8 0x97437340703232707340703232707320)) = box28249_6_gram9_run0 := by decide +kernel

private theorem box28249_6_gram9_run : box28249_6_gram7_right.bind (run row28249Orientation.signs 8 0x97437340703232707340703232707320) = box28249_6_gram9_run0 :=
  box28249_6_gram9_run0_eq

private def box28249_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram9_run0 0 0 0 10 (-109876035371258) false).map Grid.toRows)
private def box28249_6_gram9_left : Option (Grid 12) := box28249_6_gram9_leftRows.map Grid.ofRows
private theorem box28249_6_gram9_left_eq : splitChild? row28249Orientation.signs box28249_6_gram9_run0 0 0 0 10 (-109876035371258) false = box28249_6_gram9_left := by decide +kernel

private def box28249_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram9_run0 0 0 0 10 (-109876035371258) true).map Grid.toRows)
private def box28249_6_gram9_right : Option (Grid 12) := box28249_6_gram9_rightRows.map Grid.ofRows
private theorem box28249_6_gram9_right_eq : splitChild? row28249Orientation.signs box28249_6_gram9_run0 0 0 0 10 (-109876035371258) true = box28249_6_gram9_right := by decide +kernel

private def box28249_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram9_left.bind (run row28249Orientation.signs 30 0x80a4a08484939873807387a1a490a190a470739471947184703287a1a98132a0a490a390a1907190a970a2709740703232a0a320a38287a082a0a270))).map Grid.toRows)
private def box28249_6_gram10_run0 : Option (Grid 12) := box28249_6_gram10_run0Rows.map Grid.ofRows
private theorem box28249_6_gram10_run0_eq : (box28249_6_gram9_left.bind (run row28249Orientation.signs 30 0x80a4a08484939873807387a1a490a190a470739471947184703287a1a98132a0a490a390a1907190a970a2709740703232a0a320a38287a082a0a270)) = box28249_6_gram10_run0 := by decide +kernel

private theorem box28249_6_gram10_run : box28249_6_gram9_left.bind (run row28249Orientation.signs 30 0x80a4a08484939873807387a1a490a190a470739471947184703287a1a98132a0a490a390a1907190a970a2709740703232a0a320a38287a082a0a270) = box28249_6_gram10_run0 :=
  box28249_6_gram10_run0_eq

def box28249_6_gram10 : Tree 12 := .close 30 0x80a4a08484939873807387a1a490a190a470739471947184703287a1a98132a0a490a390a1907190a970a2709740703232a0a320a38287a082a0a270
private theorem box28249_6_gram10_checked : box28249_6_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram10_run (by decide +kernel)

private def box28249_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram9_right.bind (run row28249Orientation.signs 32 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a6209510921050a9b0a863976097a98321737692a382ba8187a082a032a0a490a3907190a970a2709270974073407140a1302130a320a382703282a032a0a370a270))).map Grid.toRows)
private def box28249_6_gram11_run0 : Option (Grid 12) := box28249_6_gram11_run0Rows.map Grid.ofRows
private theorem box28249_6_gram11_run0_eq : (box28249_6_gram9_right.bind (run row28249Orientation.signs 32 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a6209510921050a9b0a863976097a98321737692a382ba8187a082a032a0a490a3907190a970a2709270974073407140a1302130a320a382703282a032a0a370a270)) = box28249_6_gram11_run0 := by decide +kernel

private def box28249_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram11_run0.bind (run row28249Orientation.signs 32 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a620))).map Grid.toRows)
private def box28249_6_gram11_run32 : Option (Grid 12) := box28249_6_gram11_run32Rows.map Grid.ofRows
private theorem box28249_6_gram11_run32_eq : (box28249_6_gram11_run0.bind (run row28249Orientation.signs 32 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a620)) = box28249_6_gram11_run32 := by decide +kernel

private def box28249_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram11_run32.bind (run row28249Orientation.signs 7 0x32baa2b8b3a8ba96b296a6b5b9a5))).map Grid.toRows)
private def box28249_6_gram11_run64 : Option (Grid 12) := box28249_6_gram11_run64Rows.map Grid.ofRows
private theorem box28249_6_gram11_run64_eq : (box28249_6_gram11_run32.bind (run row28249Orientation.signs 7 0x32baa2b8b3a8ba96b296a6b5b9a5)) = box28249_6_gram11_run64 := by decide +kernel

private theorem box28249_6_gram11_run : box28249_6_gram9_right.bind (run row28249Orientation.signs 71 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a6209510921050a9b0a863976097a98321737692a382ba8187a082a032a0a490a3907190a970a2709270974073407140a1302130a320a382703282a032a0a370a270) = box28249_6_gram11_run64 :=
  run_from_eq row28249Orientation.signs 32 39 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a6209510921050a9b0a863976097a98321737692a382ba8187a082a032a0a490a3907190a970a2709270974073407140a1302130a320a382703282a032a0a370a270 box28249_6_gram11_run0_eq (run_from_eq row28249Orientation.signs 32 7 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a620 box28249_6_gram11_run32_eq (box28249_6_gram11_run64_eq))

def box28249_6_gram11 : Tree 12 := .close 71 0x32baa2b8b3a8ba96b296a6b5b9a5a98365738273a382a6327632b9a195a1957132a0ba90a190a970a2709740a340b0a86397b1a57394a27382737632703287a175a1a981ba90a190a4707140a6209510921050a9b0a863976097a98321737692a382ba8187a082a032a0a490a3907190a970a2709270974073407140a1302130a320a382703282a032a0a370a270
private theorem box28249_6_gram11_checked : box28249_6_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_6_gram11_run (by decide +kernel)

def box28249_6_gram9 : Tree 12 := .split 8 0x97437340703232707340703232707320 0 10 (-109876035371258) box28249_6_gram10 box28249_6_gram11
private theorem box28249_6_gram9_checked : box28249_6_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_6_gram9_run box28249_6_gram9_left_eq box28249_6_gram9_right_eq box28249_6_gram10_checked box28249_6_gram11_checked

def box28249_6_gram7 : Tree 12 := .split 0 0x0 0 7 (107907714086619) box28249_6_gram8 box28249_6_gram9
private theorem box28249_6_gram7_checked : box28249_6_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_6_gram7_run box28249_6_gram7_left_eq box28249_6_gram7_right_eq box28249_6_gram8_checked box28249_6_gram9_checked

def box28249_6_gram3 : Tree 12 := .split 3 0x703232707032 0 10 (-135519619241375) box28249_6_gram4 box28249_6_gram7
private theorem box28249_6_gram3_checked : box28249_6_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_6_gram3_run box28249_6_gram3_left_eq box28249_6_gram3_right_eq box28249_6_gram4_checked box28249_6_gram7_checked

def box28249_6_gram1 : Tree 12 := .split 5 0xa091a981a190a981a190 0 7 (79199230906519) box28249_6_gram2 box28249_6_gram3
private theorem box28249_6_gram1_checked : box28249_6_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_6_gram1_run box28249_6_gram1_left_eq box28249_6_gram1_right_eq box28249_6_gram2_checked box28249_6_gram3_checked

private def box28249_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_6_gram12_run0 : Option (Grid 12) := box28249_6_gram12_run0Rows.map Grid.ofRows
private theorem box28249_6_gram12_run0_eq : (box28249_6_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_6_gram12_run0 := by decide +kernel

private theorem box28249_6_gram12_run : box28249_6_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_6_gram12_run0 :=
  box28249_6_gram12_run0_eq

private def box28249_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram12_run0 0 0 0 7 (79199230906519) false).map Grid.toRows)
private def box28249_6_gram12_left : Option (Grid 12) := box28249_6_gram12_leftRows.map Grid.ofRows
private theorem box28249_6_gram12_left_eq : splitChild? row28249Orientation.signs box28249_6_gram12_run0 0 0 0 7 (79199230906519) false = box28249_6_gram12_left := by decide +kernel

private def box28249_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram12_run0 0 0 0 7 (79199230906519) true).map Grid.toRows)
private def box28249_6_gram12_right : Option (Grid 12) := box28249_6_gram12_rightRows.map Grid.ofRows
private theorem box28249_6_gram12_right_eq : splitChild? row28249Orientation.signs box28249_6_gram12_run0 0 0 0 7 (79199230906519) true = box28249_6_gram12_right := by decide +kernel

private def box28249_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram12_left.bind (run row28249Orientation.signs 11 0xb051951095735091b78195718741a4907190a9709740))).map Grid.toRows)
private def box28249_6_gram13_run0 : Option (Grid 12) := box28249_6_gram13_run0Rows.map Grid.ofRows
private theorem box28249_6_gram13_run0_eq : (box28249_6_gram12_left.bind (run row28249Orientation.signs 11 0xb051951095735091b78195718741a4907190a9709740)) = box28249_6_gram13_run0 := by decide +kernel

private theorem box28249_6_gram13_run : box28249_6_gram12_left.bind (run row28249Orientation.signs 11 0xb051951095735091b78195718741a4907190a9709740) = box28249_6_gram13_run0 :=
  box28249_6_gram13_run0_eq

private def box28249_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram13_run0 0 0 0 10 (-32358774773365) false).map Grid.toRows)
private def box28249_6_gram13_left : Option (Grid 12) := box28249_6_gram13_leftRows.map Grid.ofRows
private theorem box28249_6_gram13_left_eq : splitChild? row28249Orientation.signs box28249_6_gram13_run0 0 0 0 10 (-32358774773365) false = box28249_6_gram13_left := by decide +kernel

private def box28249_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram13_run0 0 0 0 10 (-32358774773365) true).map Grid.toRows)
private def box28249_6_gram13_right : Option (Grid 12) := box28249_6_gram13_rightRows.map Grid.ofRows
private theorem box28249_6_gram13_right_eq : splitChild? row28249Orientation.signs box28249_6_gram13_run0 0 0 0 10 (-32358774773365) true = box28249_6_gram13_right := by decide +kernel

private def box28249_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram13_left.bind (run row28249Orientation.signs 9 0xa097a08480a3a983a083a390a970a470a340))).map Grid.toRows)
private def box28249_6_gram14_run0 : Option (Grid 12) := box28249_6_gram14_run0Rows.map Grid.ofRows
private theorem box28249_6_gram14_run0_eq : (box28249_6_gram13_left.bind (run row28249Orientation.signs 9 0xa097a08480a3a983a083a390a970a470a340)) = box28249_6_gram14_run0 := by decide +kernel

private theorem box28249_6_gram14_run : box28249_6_gram13_left.bind (run row28249Orientation.signs 9 0xa097a08480a3a983a083a390a970a470a340) = box28249_6_gram14_run0 :=
  box28249_6_gram14_run0_eq

def box28249_6_gram14 : Tree 12 := .close 9 0xa097a08480a3a983a083a390a970a470a340
private theorem box28249_6_gram14_checked : box28249_6_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram14_run (by decide +kernel)

private def box28249_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram13_right.bind (run row28249Orientation.signs 26 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984087408430951050a9b7a8b0a887a380a3a983ba81a190a940a340))).map Grid.toRows)
private def box28249_6_gram15_run0 : Option (Grid 12) := box28249_6_gram15_run0Rows.map Grid.ofRows
private theorem box28249_6_gram15_run0_eq : (box28249_6_gram13_right.bind (run row28249Orientation.signs 26 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984087408430951050a9b7a8b0a887a380a3a983ba81a190a940a340)) = box28249_6_gram15_run0 := by decide +kernel

private theorem box28249_6_gram15_run : box28249_6_gram13_right.bind (run row28249Orientation.signs 26 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984087408430951050a9b7a8b0a887a380a3a983ba81a190a940a340) = box28249_6_gram15_run0 :=
  box28249_6_gram15_run0_eq

def box28249_6_gram15 : Tree 12 := .close 26 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984087408430951050a9b7a8b0a887a380a3a983ba81a190a940a340
private theorem box28249_6_gram15_checked : box28249_6_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box28249_6_gram15_run (by decide +kernel)

def box28249_6_gram13 : Tree 12 := .split 11 0xb051951095735091b78195718741a4907190a9709740 0 10 (-32358774773365) box28249_6_gram14 box28249_6_gram15
private theorem box28249_6_gram13_checked : box28249_6_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box28249_6_gram13_run box28249_6_gram13_left_eq box28249_6_gram13_right_eq box28249_6_gram14_checked box28249_6_gram15_checked

private def box28249_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram12_right.bind (run row28249Orientation.signs 2 0x70323270))).map Grid.toRows)
private def box28249_6_gram16_run0 : Option (Grid 12) := box28249_6_gram16_run0Rows.map Grid.ofRows
private theorem box28249_6_gram16_run0_eq : (box28249_6_gram12_right.bind (run row28249Orientation.signs 2 0x70323270)) = box28249_6_gram16_run0 := by decide +kernel

private theorem box28249_6_gram16_run : box28249_6_gram12_right.bind (run row28249Orientation.signs 2 0x70323270) = box28249_6_gram16_run0 :=
  box28249_6_gram16_run0_eq

private def box28249_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram16_run0 0 0 0 10 (-32358774773365) false).map Grid.toRows)
private def box28249_6_gram16_left : Option (Grid 12) := box28249_6_gram16_leftRows.map Grid.ofRows
private theorem box28249_6_gram16_left_eq : splitChild? row28249Orientation.signs box28249_6_gram16_run0 0 0 0 10 (-32358774773365) false = box28249_6_gram16_left := by decide +kernel

private def box28249_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram16_run0 0 0 0 10 (-32358774773365) true).map Grid.toRows)
private def box28249_6_gram16_right : Option (Grid 12) := box28249_6_gram16_rightRows.map Grid.ofRows
private theorem box28249_6_gram16_right_eq : splitChild? row28249Orientation.signs box28249_6_gram16_run0 0 0 0 10 (-32358774773365) true = box28249_6_gram16_right := by decide +kernel

private def box28249_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram16_left.bind (run row28249Orientation.signs 1 0xa430))).map Grid.toRows)
private def box28249_6_gram17_run0 : Option (Grid 12) := box28249_6_gram17_run0Rows.map Grid.ofRows
private theorem box28249_6_gram17_run0_eq : (box28249_6_gram16_left.bind (run row28249Orientation.signs 1 0xa430)) = box28249_6_gram17_run0 := by decide +kernel

private theorem box28249_6_gram17_run : box28249_6_gram16_left.bind (run row28249Orientation.signs 1 0xa430) = box28249_6_gram17_run0 :=
  box28249_6_gram17_run0_eq

private def box28249_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram17_run0 0 0 0 7 (107907714086619) false).map Grid.toRows)
private def box28249_6_gram17_left : Option (Grid 12) := box28249_6_gram17_leftRows.map Grid.ofRows
private theorem box28249_6_gram17_left_eq : splitChild? row28249Orientation.signs box28249_6_gram17_run0 0 0 0 7 (107907714086619) false = box28249_6_gram17_left := by decide +kernel

private def box28249_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram17_run0 0 0 0 7 (107907714086619) true).map Grid.toRows)
private def box28249_6_gram17_right : Option (Grid 12) := box28249_6_gram17_rightRows.map Grid.ofRows
private theorem box28249_6_gram17_right_eq : splitChild? row28249Orientation.signs box28249_6_gram17_run0 0 0 0 7 (107907714086619) true = box28249_6_gram17_right := by decide +kernel

private def box28249_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram17_left.bind (run row28249Orientation.signs 32 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a387937632ba90a190b9703270b7a873a8b0a8639787a38793a9839273b0627632b7813270a340639760977692ba818741a1907190a970a470a370927097407340))).map Grid.toRows)
private def box28249_6_gram18_run0 : Option (Grid 12) := box28249_6_gram18_run0Rows.map Grid.ofRows
private theorem box28249_6_gram18_run0_eq : (box28249_6_gram17_left.bind (run row28249Orientation.signs 32 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a387937632ba90a190b9703270b7a873a8b0a8639787a38793a9839273b0627632b7813270a340639760977692ba818741a1907190a970a470a370927097407340)) = box28249_6_gram18_run0 := by decide +kernel

private def box28249_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram18_run0.bind (run row28249Orientation.signs 14 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a3))).map Grid.toRows)
private def box28249_6_gram18_run32 : Option (Grid 12) := box28249_6_gram18_run32Rows.map Grid.ofRows
private theorem box28249_6_gram18_run32_eq : (box28249_6_gram18_run0.bind (run row28249Orientation.signs 14 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a3)) = box28249_6_gram18_run32 := by decide +kernel

private theorem box28249_6_gram18_run : box28249_6_gram17_left.bind (run row28249Orientation.signs 46 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a387937632ba90a190b9703270b7a873a8b0a8639787a38793a9839273b0627632b7813270a340639760977692ba818741a1907190a970a470a370927097407340) = box28249_6_gram18_run32 :=
  run_from_eq row28249Orientation.signs 32 14 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a387937632ba90a190b9703270b7a873a8b0a8639787a38793a9839273b0627632b7813270a340639760977692ba818741a1907190a970a470a370927097407340 box28249_6_gram18_run0_eq (box28249_6_gram18_run32_eq)

def box28249_6_gram18 : Tree 12 := .close 46 0xb072b0a7b796b296b0627632b971b7a873a863976097b796b1a587a387937632ba90a190b9703270b7a873a8b0a8639787a38793a9839273b0627632b7813270a340639760977692ba818741a1907190a970a470a370927097407340
private theorem box28249_6_gram18_checked : box28249_6_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram18_run (by decide +kernel)

private def box28249_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram17_right.bind (run row28249Orientation.signs 7 0x7032a37032709743703232707320))).map Grid.toRows)
private def box28249_6_gram19_run0 : Option (Grid 12) := box28249_6_gram19_run0Rows.map Grid.ofRows
private theorem box28249_6_gram19_run0_eq : (box28249_6_gram17_right.bind (run row28249Orientation.signs 7 0x7032a37032709743703232707320)) = box28249_6_gram19_run0 := by decide +kernel

private theorem box28249_6_gram19_run : box28249_6_gram17_right.bind (run row28249Orientation.signs 7 0x7032a37032709743703232707320) = box28249_6_gram19_run0 :=
  box28249_6_gram19_run0_eq

private def box28249_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram19_run0 0 0 0 10 (-58295613137253) false).map Grid.toRows)
private def box28249_6_gram19_left : Option (Grid 12) := box28249_6_gram19_leftRows.map Grid.ofRows
private theorem box28249_6_gram19_left_eq : splitChild? row28249Orientation.signs box28249_6_gram19_run0 0 0 0 10 (-58295613137253) false = box28249_6_gram19_left := by decide +kernel

private def box28249_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_6_gram19_run0 0 0 0 10 (-58295613137253) true).map Grid.toRows)
private def box28249_6_gram19_right : Option (Grid 12) := box28249_6_gram19_rightRows.map Grid.ofRows
private theorem box28249_6_gram19_right_eq : splitChild? row28249Orientation.signs box28249_6_gram19_run0 0 0 0 10 (-58295613137253) true = box28249_6_gram19_right := by decide +kernel

private def box28249_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram19_left.bind (run row28249Orientation.signs 32 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a587a380a38793b762b0627632ba819571a620921063976097b2967394719421737692763275a192a032a0a190a970a370a2709740734071402130703232a0a270))).map Grid.toRows)
private def box28249_6_gram20_run0 : Option (Grid 12) := box28249_6_gram20_run0Rows.map Grid.ofRows
private theorem box28249_6_gram20_run0_eq : (box28249_6_gram19_left.bind (run row28249Orientation.signs 32 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a587a380a38793b762b0627632ba819571a620921063976097b2967394719421737692763275a192a032a0a190a970a370a2709740734071402130703232a0a270)) = box28249_6_gram20_run0 := by decide +kernel

private def box28249_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram20_run0.bind (run row28249Orientation.signs 32 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a5))).map Grid.toRows)
private def box28249_6_gram20_run32 : Option (Grid 12) := box28249_6_gram20_run32Rows.map Grid.ofRows
private theorem box28249_6_gram20_run32_eq : (box28249_6_gram20_run0.bind (run row28249Orientation.signs 32 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a5)) = box28249_6_gram20_run32 := by decide +kernel

private def box28249_6_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram20_run32.bind (run row28249Orientation.signs 28 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a6327632))).map Grid.toRows)
private def box28249_6_gram20_run64 : Option (Grid 12) := box28249_6_gram20_run64Rows.map Grid.ofRows
private theorem box28249_6_gram20_run64_eq : (box28249_6_gram20_run32.bind (run row28249Orientation.signs 28 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a6327632)) = box28249_6_gram20_run64 := by decide +kernel

private theorem box28249_6_gram20_run : box28249_6_gram19_left.bind (run row28249Orientation.signs 92 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a587a380a38793b762b0627632ba819571a620921063976097b2967394719421737692763275a192a032a0a190a970a370a2709740734071402130703232a0a270) = box28249_6_gram20_run64 :=
  run_from_eq row28249Orientation.signs 32 60 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a587a380a38793b762b0627632ba819571a620921063976097b2967394719421737692763275a192a032a0a190a970a370a2709740734071402130703232a0a270 box28249_6_gram20_run0_eq (run_from_eq row28249Orientation.signs 32 28 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a5 box28249_6_gram20_run32_eq (box28249_6_gram20_run64_eq))

def box28249_6_gram20 : Tree 12 := .close 92 0xa273a263a653a3b263a2b382a63282b1539182a032a0951063a950a9a3b8b3a895b6ba96b296a296a6b5b1a573946573507363a2a632763295a175a1b971ba21b32192a032a0a190a970a270974071402130b7a86397b796b296a296a6b5b1a565732173a6327632703275a1b971ba90b7a8b0a86397b1a587a380a38793b762b0627632ba819571a620921063976097b2967394719421737692763275a192a032a0a190a970a370a2709740734071402130703232a0a270
private theorem box28249_6_gram20_checked : box28249_6_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_6_gram20_run (by decide +kernel)

private def box28249_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram19_right.bind (run row28249Orientation.signs 22 0x21b8b2a8b296b1a52173b9a092a082a0ba90a190a970974071402130b0a880a37032ba8132a0a370a270a130))).map Grid.toRows)
private def box28249_6_gram21_run0 : Option (Grid 12) := box28249_6_gram21_run0Rows.map Grid.ofRows
private theorem box28249_6_gram21_run0_eq : (box28249_6_gram19_right.bind (run row28249Orientation.signs 22 0x21b8b2a8b296b1a52173b9a092a082a0ba90a190a970974071402130b0a880a37032ba8132a0a370a270a130)) = box28249_6_gram21_run0 := by decide +kernel

private theorem box28249_6_gram21_run : box28249_6_gram19_right.bind (run row28249Orientation.signs 22 0x21b8b2a8b296b1a52173b9a092a082a0ba90a190a970974071402130b0a880a37032ba8132a0a370a270a130) = box28249_6_gram21_run0 :=
  box28249_6_gram21_run0_eq

def box28249_6_gram21 : Tree 12 := .close 22 0x21b8b2a8b296b1a52173b9a092a082a0ba90a190a970974071402130b0a880a37032ba8132a0a370a270a130
private theorem box28249_6_gram21_checked : box28249_6_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_6_gram21_run (by decide +kernel)

def box28249_6_gram19 : Tree 12 := .split 7 0x7032a37032709743703232707320 0 10 (-58295613137253) box28249_6_gram20 box28249_6_gram21
private theorem box28249_6_gram19_checked : box28249_6_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box28249_6_gram19_run box28249_6_gram19_left_eq box28249_6_gram19_right_eq box28249_6_gram20_checked box28249_6_gram21_checked

def box28249_6_gram17 : Tree 12 := .split 1 0xa430 0 7 (107907714086619) box28249_6_gram18 box28249_6_gram19
private theorem box28249_6_gram17_checked : box28249_6_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box28249_6_gram17_run box28249_6_gram17_left_eq box28249_6_gram17_right_eq box28249_6_gram18_checked box28249_6_gram19_checked

private def box28249_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_6_gram16_right.bind (run row28249Orientation.signs 27 0x84b0b4a0ba90b490b910b410b0a8b1a5b091b451ba90b0a8b1a5b081ba908130b0a8b1a580a354a1ba81a190a940a340a470a430a130))).map Grid.toRows)
private def box28249_6_gram22_run0 : Option (Grid 12) := box28249_6_gram22_run0Rows.map Grid.ofRows
private theorem box28249_6_gram22_run0_eq : (box28249_6_gram16_right.bind (run row28249Orientation.signs 27 0x84b0b4a0ba90b490b910b410b0a8b1a5b091b451ba90b0a8b1a5b081ba908130b0a8b1a580a354a1ba81a190a940a340a470a430a130)) = box28249_6_gram22_run0 := by decide +kernel

private theorem box28249_6_gram22_run : box28249_6_gram16_right.bind (run row28249Orientation.signs 27 0x84b0b4a0ba90b490b910b410b0a8b1a5b091b451ba90b0a8b1a5b081ba908130b0a8b1a580a354a1ba81a190a940a340a470a430a130) = box28249_6_gram22_run0 :=
  box28249_6_gram22_run0_eq

def box28249_6_gram22 : Tree 12 := .close 27 0x84b0b4a0ba90b490b910b410b0a8b1a5b091b451ba90b0a8b1a5b081ba908130b0a8b1a580a354a1ba81a190a940a340a470a430a130
private theorem box28249_6_gram22_checked : box28249_6_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box28249_6_gram22_run (by decide +kernel)

def box28249_6_gram16 : Tree 12 := .split 2 0x70323270 0 10 (-32358774773365) box28249_6_gram17 box28249_6_gram22
private theorem box28249_6_gram16_checked : box28249_6_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box28249_6_gram16_run box28249_6_gram16_left_eq box28249_6_gram16_right_eq box28249_6_gram17_checked box28249_6_gram22_checked

def box28249_6_gram12 : Tree 12 := .split 1 0xa930 0 7 (79199230906519) box28249_6_gram13 box28249_6_gram16
private theorem box28249_6_gram12_checked : box28249_6_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_6_gram12_run box28249_6_gram12_left_eq box28249_6_gram12_right_eq box28249_6_gram13_checked box28249_6_gram16_checked

def box28249_6_gram0 : Tree 12 := .split 6 0x6390a083a273953190318230 0 10 (-84232451501141) box28249_6_gram1 box28249_6_gram12
private theorem box28249_6_gram0_checked : box28249_6_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_6_start = true :=
  Tree.checkToFrom_split_eq box28249_6_gram0_run box28249_6_gram0_left_eq box28249_6_gram0_right_eq box28249_6_gram1_checked box28249_6_gram12_checked

def box28249_6 : CoherenceTree 12 := .box box28249_6_gram0

theorem box28249_6_checked : box28249_6.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box28249_6_gram0)
    box28249_6_start_eq box28249_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
