module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12415_10_start : Option (Grid 12) := box12415_10_startRows.map Grid.ofRows
private theorem box12415_10_start_eq : (some (angleStart row12415Pattern row12415Cuts (207482242207841, 207851678114774))) = box12415_10_start := by decide +kernel

private def box12415_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_start.bind (run row12415Orientation.signs 30 0xb4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a992a761a4ba648143a37263724381))).map Grid.toRows)
private def box12415_10_gram0_run0 : Option (Grid 12) := box12415_10_gram0_run0Rows.map Grid.ofRows
private theorem box12415_10_gram0_run0_eq : (box12415_10_start.bind (run row12415Orientation.signs 30 0xb4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a992a761a4ba648143a37263724381)) = box12415_10_gram0_run0 := by decide +kernel

private theorem box12415_10_gram0_run : box12415_10_start.bind (run row12415Orientation.signs 30 0xb4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a992a761a4ba648143a37263724381) = box12415_10_gram0_run0 :=
  box12415_10_gram0_run0_eq

private def box12415_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram0_run0 0 0 3 5 (-114282486538878) false).map Grid.toRows)
private def box12415_10_gram0_left : Option (Grid 12) := box12415_10_gram0_leftRows.map Grid.ofRows
private theorem box12415_10_gram0_left_eq : splitChild? row12415Orientation.signs box12415_10_gram0_run0 0 0 3 5 (-114282486538878) false = box12415_10_gram0_left := by decide +kernel

private def box12415_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram0_run0 0 0 3 5 (-114282486538878) true).map Grid.toRows)
private def box12415_10_gram0_right : Option (Grid 12) := box12415_10_gram0_rightRows.map Grid.ofRows
private theorem box12415_10_gram0_right_eq : splitChild? row12415Orientation.signs box12415_10_gram0_run0 0 0 3 5 (-114282486538878) true = box12415_10_gram0_right := by decide +kernel

private def box12415_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram0_left.bind (run row12415Orientation.signs 31 0xa39593859875a37598b495a4a5738753a54393a29271a32121303210b4a953a7a375ba94ba64a573a543a372a241a3212130321053a721a4a2544253a543))).map Grid.toRows)
private def box12415_10_gram1_run0 : Option (Grid 12) := box12415_10_gram1_run0Rows.map Grid.ofRows
private theorem box12415_10_gram1_run0_eq : (box12415_10_gram0_left.bind (run row12415Orientation.signs 31 0xa39593859875a37598b495a4a5738753a54393a29271a32121303210b4a953a7a375ba94ba64a573a543a372a241a3212130321053a721a4a2544253a543)) = box12415_10_gram1_run0 := by decide +kernel

private theorem box12415_10_gram1_run : box12415_10_gram0_left.bind (run row12415Orientation.signs 31 0xa39593859875a37598b495a4a5738753a54393a29271a32121303210b4a953a7a375ba94ba64a573a543a372a241a3212130321053a721a4a2544253a543) = box12415_10_gram1_run0 :=
  box12415_10_gram1_run0_eq

def box12415_10_gram1 : Tree 12 := .close 31 0xa39593859875a37598b495a4a5738753a54393a29271a32121303210b4a953a7a375ba94ba64a573a543a372a241a3212130321053a721a4a2544253a543
private theorem box12415_10_gram1_checked : box12415_10_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_10_gram1_run (by decide +kernel)

private def box12415_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64))).map Grid.toRows)
private def box12415_10_gram2_run0 : Option (Grid 12) := box12415_10_gram2_run0Rows.map Grid.ofRows
private theorem box12415_10_gram2_run0_eq : (box12415_10_gram0_right.bind (run row12415Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64)) = box12415_10_gram2_run0 := by decide +kernel

private def box12415_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram2_run0.bind (run row12415Orientation.signs 4 0xb4a9ba94ba64b4a9))).map Grid.toRows)
private def box12415_10_gram2_run32 : Option (Grid 12) := box12415_10_gram2_run32Rows.map Grid.ofRows
private theorem box12415_10_gram2_run32_eq : (box12415_10_gram2_run0.bind (run row12415Orientation.signs 4 0xb4a9ba94ba64b4a9)) = box12415_10_gram2_run32 := by decide +kernel

private theorem box12415_10_gram2_run : box12415_10_gram0_right.bind (run row12415Orientation.signs 36 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64) = box12415_10_gram2_run32 :=
  run_from_eq row12415Orientation.signs 32 4 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64 box12415_10_gram2_run0_eq (box12415_10_gram2_run32_eq)

private def box12415_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram2_run32 0 0 1 5 (115619683091268) false).map Grid.toRows)
private def box12415_10_gram2_left : Option (Grid 12) := box12415_10_gram2_leftRows.map Grid.ofRows
private theorem box12415_10_gram2_left_eq : splitChild? row12415Orientation.signs box12415_10_gram2_run32 0 0 1 5 (115619683091268) false = box12415_10_gram2_left := by decide +kernel

private def box12415_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram2_run32 0 0 1 5 (115619683091268) true).map Grid.toRows)
private def box12415_10_gram2_right : Option (Grid 12) := box12415_10_gram2_rightRows.map Grid.ofRows
private theorem box12415_10_gram2_right_eq : splitChild? row12415Orientation.signs box12415_10_gram2_run32 0 0 1 5 (115619683091268) true = box12415_10_gram2_right := by decide +kernel

private def box12415_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram2_left.bind (run row12415Orientation.signs 7 0xb4a998b4ba94ba6496bab4a9ba94))).map Grid.toRows)
private def box12415_10_gram3_run0 : Option (Grid 12) := box12415_10_gram3_run0Rows.map Grid.ofRows
private theorem box12415_10_gram3_run0_eq : (box12415_10_gram2_left.bind (run row12415Orientation.signs 7 0xb4a998b4ba94ba6496bab4a9ba94)) = box12415_10_gram3_run0 := by decide +kernel

private theorem box12415_10_gram3_run : box12415_10_gram2_left.bind (run row12415Orientation.signs 7 0xb4a998b4ba94ba6496bab4a9ba94) = box12415_10_gram3_run0 :=
  box12415_10_gram3_run0_eq

private def box12415_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram3_run0 0 0 3 5 (-69344102701564) false).map Grid.toRows)
private def box12415_10_gram3_left : Option (Grid 12) := box12415_10_gram3_leftRows.map Grid.ofRows
private theorem box12415_10_gram3_left_eq : splitChild? row12415Orientation.signs box12415_10_gram3_run0 0 0 3 5 (-69344102701564) false = box12415_10_gram3_left := by decide +kernel

private def box12415_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram3_run0 0 0 3 5 (-69344102701564) true).map Grid.toRows)
private def box12415_10_gram3_right : Option (Grid 12) := box12415_10_gram3_rightRows.map Grid.ofRows
private theorem box12415_10_gram3_right_eq : splitChild? row12415Orientation.signs box12415_10_gram3_run0 0 0 3 5 (-69344102701564) true = box12415_10_gram3_right := by decide +kernel

private def box12415_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram3_left.bind (run row12415Orientation.signs 2 0x87534253))).map Grid.toRows)
private def box12415_10_gram4_run0 : Option (Grid 12) := box12415_10_gram4_run0Rows.map Grid.ofRows
private theorem box12415_10_gram4_run0_eq : (box12415_10_gram3_left.bind (run row12415Orientation.signs 2 0x87534253)) = box12415_10_gram4_run0 := by decide +kernel

private theorem box12415_10_gram4_run : box12415_10_gram3_left.bind (run row12415Orientation.signs 2 0x87534253) = box12415_10_gram4_run0 :=
  box12415_10_gram4_run0_eq

private def box12415_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram4_run0 0 0 1 5 (72108931745805) false).map Grid.toRows)
private def box12415_10_gram4_left : Option (Grid 12) := box12415_10_gram4_leftRows.map Grid.ofRows
private theorem box12415_10_gram4_left_eq : splitChild? row12415Orientation.signs box12415_10_gram4_run0 0 0 1 5 (72108931745805) false = box12415_10_gram4_left := by decide +kernel

private def box12415_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram4_run0 0 0 1 5 (72108931745805) true).map Grid.toRows)
private def box12415_10_gram4_right : Option (Grid 12) := box12415_10_gram4_rightRows.map Grid.ofRows
private theorem box12415_10_gram4_right_eq : splitChild? row12415Orientation.signs box12415_10_gram4_run0 0 0 1 5 (72108931745805) true = box12415_10_gram4_right := by decide +kernel

private def box12415_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram4_left.bind (run row12415Orientation.signs 22 0xa17571838173815353a771a587958195817598b495a4a351a54184b9987595a491a451a4a1549154a571a541))).map Grid.toRows)
private def box12415_10_gram5_run0 : Option (Grid 12) := box12415_10_gram5_run0Rows.map Grid.ofRows
private theorem box12415_10_gram5_run0_eq : (box12415_10_gram4_left.bind (run row12415Orientation.signs 22 0xa17571838173815353a771a587958195817598b495a4a351a54184b9987595a491a451a4a1549154a571a541)) = box12415_10_gram5_run0 := by decide +kernel

private theorem box12415_10_gram5_run : box12415_10_gram4_left.bind (run row12415Orientation.signs 22 0xa17571838173815353a771a587958195817598b495a4a351a54184b9987595a491a451a4a1549154a571a541) = box12415_10_gram5_run0 :=
  box12415_10_gram5_run0_eq

def box12415_10_gram5 : Tree 12 := .close 22 0xa17571838173815353a771a587958195817598b495a4a351a54184b9987595a491a451a4a1549154a571a541
private theorem box12415_10_gram5_checked : box12415_10_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12415_10_gram5_run (by decide +kernel)

private def box12415_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram4_right.bind (run row12415Orientation.signs 8 0x42512130321021303210213032102153))).map Grid.toRows)
private def box12415_10_gram6_run0 : Option (Grid 12) := box12415_10_gram6_run0Rows.map Grid.ofRows
private theorem box12415_10_gram6_run0_eq : (box12415_10_gram4_right.bind (run row12415Orientation.signs 8 0x42512130321021303210213032102153)) = box12415_10_gram6_run0 := by decide +kernel

private theorem box12415_10_gram6_run : box12415_10_gram4_right.bind (run row12415Orientation.signs 8 0x42512130321021303210213032102153) = box12415_10_gram6_run0 :=
  box12415_10_gram6_run0_eq

private def box12415_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram6_run0 0 0 3 5 (-91813294620221) false).map Grid.toRows)
private def box12415_10_gram6_left : Option (Grid 12) := box12415_10_gram6_leftRows.map Grid.ofRows
private theorem box12415_10_gram6_left_eq : splitChild? row12415Orientation.signs box12415_10_gram6_run0 0 0 3 5 (-91813294620221) false = box12415_10_gram6_left := by decide +kernel

private def box12415_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram6_run0 0 0 3 5 (-91813294620221) true).map Grid.toRows)
private def box12415_10_gram6_right : Option (Grid 12) := box12415_10_gram6_rightRows.map Grid.ofRows
private theorem box12415_10_gram6_right_eq : splitChild? row12415Orientation.signs box12415_10_gram6_run0 0 0 3 5 (-91813294620221) true = box12415_10_gram6_right := by decide +kernel

private def box12415_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram6_left.bind (run row12415Orientation.signs 32 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a861425143218170213061203210728584756084748382737453825381437432713251327032708142514321817021303210728586b4827382538143703282714251403143212130321086b984b965a9a8759875875342532153a543))).map Grid.toRows)
private def box12415_10_gram7_run0 : Option (Grid 12) := box12415_10_gram7_run0Rows.map Grid.ofRows
private theorem box12415_10_gram7_run0_eq : (box12415_10_gram6_left.bind (run row12415Orientation.signs 32 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a861425143218170213061203210728584756084748382737453825381437432713251327032708142514321817021303210728586b4827382538143703282714251403143212130321086b984b965a9a8759875875342532153a543)) = box12415_10_gram7_run0 := by decide +kernel

private def box12415_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram7_run0.bind (run row12415Orientation.signs 32 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a8614251432181702130612032107285847560847483827374538253))).map Grid.toRows)
private def box12415_10_gram7_run32 : Option (Grid 12) := box12415_10_gram7_run32Rows.map Grid.ofRows
private theorem box12415_10_gram7_run32_eq : (box12415_10_gram7_run0.bind (run row12415Orientation.signs 32 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a8614251432181702130612032107285847560847483827374538253)) = box12415_10_gram7_run32 := by decide +kernel

private def box12415_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram7_run32.bind (run row12415Orientation.signs 13 0x81767685876586b4658386738143637261726532713276a14321))).map Grid.toRows)
private def box12415_10_gram7_run64 : Option (Grid 12) := box12415_10_gram7_run64Rows.map Grid.ofRows
private theorem box12415_10_gram7_run64_eq : (box12415_10_gram7_run32.bind (run row12415Orientation.signs 13 0x81767685876586b4658386738143637261726532713276a14321)) = box12415_10_gram7_run64 := by decide +kernel

private theorem box12415_10_gram7_run : box12415_10_gram6_left.bind (run row12415Orientation.signs 77 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a861425143218170213061203210728584756084748382737453825381437432713251327032708142514321817021303210728586b4827382538143703282714251403143212130321086b984b965a9a8759875875342532153a543) = box12415_10_gram7_run64 :=
  run_from_eq row12415Orientation.signs 32 45 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a861425143218170213061203210728584756084748382737453825381437432713251327032708142514321817021303210728586b4827382538143703282714251403143212130321086b984b965a9a8759875875342532153a543 box12415_10_gram7_run0_eq (run_from_eq row12415Orientation.signs 32 13 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a8614251432181702130612032107285847560847483827374538253 box12415_10_gram7_run32_eq (box12415_10_gram7_run64_eq))

def box12415_10_gram7 : Tree 12 := .close 77 0x81767685876586b4658386738143637261726532713276a1432121303210b4a97285847586b463b4ba84b384b36474838273637261727432713276a1a871a861425143218170213061203210728584756084748382737453825381437432713251327032708142514321817021303210728586b4827382538143703282714251403143212130321086b984b965a9a8759875875342532153a543
private theorem box12415_10_gram7_checked : box12415_10_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_10_gram7_run (by decide +kernel)

private def box12415_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram6_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_10_gram8_run0 : Option (Grid 12) := box12415_10_gram8_run0Rows.map Grid.ofRows
private theorem box12415_10_gram8_run0_eq : (box12415_10_gram6_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_10_gram8_run0 := by decide +kernel

private theorem box12415_10_gram8_run : box12415_10_gram6_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_10_gram8_run0 :=
  box12415_10_gram8_run0_eq

private def box12415_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram8_run0 0 0 1 5 (93864307418536) false).map Grid.toRows)
private def box12415_10_gram8_left : Option (Grid 12) := box12415_10_gram8_leftRows.map Grid.ofRows
private theorem box12415_10_gram8_left_eq : splitChild? row12415Orientation.signs box12415_10_gram8_run0 0 0 1 5 (93864307418536) false = box12415_10_gram8_left := by decide +kernel

private def box12415_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram8_run0 0 0 1 5 (93864307418536) true).map Grid.toRows)
private def box12415_10_gram8_right : Option (Grid 12) := box12415_10_gram8_rightRows.map Grid.ofRows
private theorem box12415_10_gram8_right_eq : splitChild? row12415Orientation.signs box12415_10_gram8_run0 0 0 1 5 (93864307418536) true = box12415_10_gram8_right := by decide +kernel

private def box12415_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram8_left.bind (run row12415Orientation.signs 20 0x4031431095a4a5414031431074a591a4a154a5714031431086b99875817591547153425140515031))).map Grid.toRows)
private def box12415_10_gram9_run0 : Option (Grid 12) := box12415_10_gram9_run0Rows.map Grid.ofRows
private theorem box12415_10_gram9_run0_eq : (box12415_10_gram8_left.bind (run row12415Orientation.signs 20 0x4031431095a4a5414031431074a591a4a154a5714031431086b99875817591547153425140515031)) = box12415_10_gram9_run0 := by decide +kernel

private theorem box12415_10_gram9_run : box12415_10_gram8_left.bind (run row12415Orientation.signs 20 0x4031431095a4a5414031431074a591a4a154a5714031431086b99875817591547153425140515031) = box12415_10_gram9_run0 :=
  box12415_10_gram9_run0_eq

private def box12415_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram9_run0 0 0 3 5 (-80578698660893) false).map Grid.toRows)
private def box12415_10_gram9_left : Option (Grid 12) := box12415_10_gram9_leftRows.map Grid.ofRows
private theorem box12415_10_gram9_left_eq : splitChild? row12415Orientation.signs box12415_10_gram9_run0 0 0 3 5 (-80578698660893) false = box12415_10_gram9_left := by decide +kernel

private def box12415_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram9_run0 0 0 3 5 (-80578698660893) true).map Grid.toRows)
private def box12415_10_gram9_right : Option (Grid 12) := box12415_10_gram9_rightRows.map Grid.ofRows
private theorem box12415_10_gram9_right_eq : splitChild? row12415Orientation.signs box12415_10_gram9_run0 0 0 3 5 (-80578698660893) true = box12415_10_gram9_right := by decide +kernel

private def box12415_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram9_left.bind (run row12415Orientation.signs 32 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384a1547183825381434381a5719351a5413210a8b984b9a8759875937598b495a491a4b184a154718381538143a57182712130321084b998758175875371532153))).map Grid.toRows)
private def box12415_10_gram10_run0 : Option (Grid 12) := box12415_10_gram10_run0Rows.map Grid.ofRows
private theorem box12415_10_gram10_run0_eq : (box12415_10_gram9_left.bind (run row12415Orientation.signs 32 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384a1547183825381434381a5719351a5413210a8b984b9a8759875937598b495a491a4b184a154718381538143a57182712130321084b998758175875371532153)) = box12415_10_gram10_run0 := by decide +kernel

private def box12415_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram10_run0.bind (run row12415Orientation.signs 29 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384))).map Grid.toRows)
private def box12415_10_gram10_run32 : Option (Grid 12) := box12415_10_gram10_run32Rows.map Grid.ofRows
private theorem box12415_10_gram10_run32_eq : (box12415_10_gram10_run0.bind (run row12415Orientation.signs 29 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384)) = box12415_10_gram10_run32 := by decide +kernel

private theorem box12415_10_gram10_run : box12415_10_gram9_left.bind (run row12415Orientation.signs 61 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384a1547183825381434381a5719351a5413210a8b984b9a8759875937598b495a491a4b184a154718381538143a57182712130321084b998758175875371532153) = box12415_10_gram10_run32 :=
  run_from_eq row12415Orientation.signs 32 29 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384a1547183825381434381a5719351a5413210a8b984b9a8759875937598b495a491a4b184a154718381538143a57182712130321084b998758175875371532153 box12415_10_gram10_run0_eq (box12415_10_gram10_run32_eq)

def box12415_10_gram10 : Tree 12 := .close 61 0x32a6a385a375a8b463b4ba94a584b38443b1a2712130a8b984b9b4a964a8b1a8b398b1987285a875937598b486b498a491a4a894b194ba84b384a1547183825381434381a5719351a5413210a8b984b9a8759875937598b495a491a4b184a154718381538143a57182712130321084b998758175875371532153
private theorem box12415_10_gram10_checked : box12415_10_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12415_10_gram10_run (by decide +kernel)

private def box12415_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram9_right.bind (run row12415Orientation.signs 32 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a5419341503132402140213084b9b398a8759875937598b486b495a491a451a4b384a1544253a571935140313240847593757183875374538153814343514051503140314310))).map Grid.toRows)
private def box12415_10_gram11_run0 : Option (Grid 12) := box12415_10_gram11_run0Rows.map Grid.ofRows
private theorem box12415_10_gram11_run0_eq : (box12415_10_gram9_right.bind (run row12415Orientation.signs 32 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a5419341503132402140213084b9b398a8759875937598b486b495a491a451a4b384a1544253a571935140313240847593757183875374538153814343514051503140314310)) = box12415_10_gram11_run0 := by decide +kernel

private def box12415_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram11_run0.bind (run row12415Orientation.signs 32 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a54193415031))).map Grid.toRows)
private def box12415_10_gram11_run32 : Option (Grid 12) := box12415_10_gram11_run32Rows.map Grid.ofRows
private theorem box12415_10_gram11_run32_eq : (box12415_10_gram11_run0.bind (run row12415Orientation.signs 32 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a54193415031)) = box12415_10_gram11_run32 := by decide +kernel

private def box12415_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram11_run32.bind (run row12415Orientation.signs 1 0x6052))).map Grid.toRows)
private def box12415_10_gram11_run64 : Option (Grid 12) := box12415_10_gram11_run64Rows.map Grid.ofRows
private theorem box12415_10_gram11_run64_eq : (box12415_10_gram11_run32.bind (run row12415Orientation.signs 1 0x6052)) = box12415_10_gram11_run64 := by decide +kernel

private theorem box12415_10_gram11_run : box12415_10_gram9_right.bind (run row12415Orientation.signs 65 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a5419341503132402140213084b9b398a8759875937598b486b495a491a451a4b384a1544253a571935140313240847593757183875374538153814343514051503140314310) = box12415_10_gram11_run64 :=
  run_from_eq row12415Orientation.signs 32 33 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a5419341503132402140213084b9b398a8759875937598b486b495a491a451a4b384a1544253a571935140313240847593757183875374538153814343514051503140314310 box12415_10_gram11_run0_eq (run_from_eq row12415Orientation.signs 32 1 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a54193415031 box12415_10_gram11_run32_eq (box12415_10_gram11_run64_eq))

def box12415_10_gram11 : Tree 12 := .close 65 0x605265a1a571a561605150414031652121306120321061a821a7a2b6b2a6b2857285a87586b4ba846084b593b493718382538143827193514351a251a5419341503132402140213084b9b398a8759875937598b486b495a491a451a4b384a1544253a571935140313240847593757183875374538153814343514051503140314310
private theorem box12415_10_gram11_checked : box12415_10_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12415_10_gram11_run (by decide +kernel)

def box12415_10_gram9 : Tree 12 := .split 20 0x4031431095a4a5414031431074a591a4a154a5714031431086b99875817591547153425140515031 3 5 (-80578698660893) box12415_10_gram10 box12415_10_gram11
private theorem box12415_10_gram9_checked : box12415_10_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box12415_10_gram9_run box12415_10_gram9_left_eq box12415_10_gram9_right_eq box12415_10_gram10_checked box12415_10_gram11_checked

private def box12415_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram8_right.bind (run row12415Orientation.signs 32 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b6728582536043634271324251403143212130321092b67285825321303210638421542130321042b66543b243824342512130321063b4b38443212130321021534251))).map Grid.toRows)
private def box12415_10_gram12_run0 : Option (Grid 12) := box12415_10_gram12_run0Rows.map Grid.ofRows
private theorem box12415_10_gram12_run0_eq : (box12415_10_gram8_right.bind (run row12415Orientation.signs 32 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b6728582536043634271324251403143212130321092b67285825321303210638421542130321042b66543b243824342512130321063b4b38443212130321021534251)) = box12415_10_gram12_run0 := by decide +kernel

private def box12415_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram12_run0.bind (run row12415Orientation.signs 32 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b67285))).map Grid.toRows)
private def box12415_10_gram12_run32 : Option (Grid 12) := box12415_10_gram12_run32Rows.map Grid.ofRows
private theorem box12415_10_gram12_run32_eq : (box12415_10_gram12_run0.bind (run row12415Orientation.signs 32 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b67285)) = box12415_10_gram12_run32 := by decide +kernel

private def box12415_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram12_run32.bind (run row12415Orientation.signs 31 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a573))).map Grid.toRows)
private def box12415_10_gram12_run64 : Option (Grid 12) := box12415_10_gram12_run64Rows.map Grid.ofRows
private theorem box12415_10_gram12_run64_eq : (box12415_10_gram12_run32.bind (run row12415Orientation.signs 31 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a573)) = box12415_10_gram12_run64 := by decide +kernel

private theorem box12415_10_gram12_run : box12415_10_gram8_right.bind (run row12415Orientation.signs 95 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b6728582536043634271324251403143212130321092b67285825321303210638421542130321042b66543b243824342512130321063b4b38443212130321021534251) = box12415_10_gram12_run64 :=
  run_from_eq row12415Orientation.signs 32 63 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b6728582536043634271324251403143212130321092b67285825321303210638421542130321042b66543b243824342512130321063b4b38443212130321021534251 box12415_10_gram12_run0_eq (run_from_eq row12415Orientation.signs 32 31 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b67285 box12415_10_gram12_run32_eq (box12415_10_gram12_run64_eq))

private def box12415_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram12_run64 0 0 3 5 (-80578698660893) false).map Grid.toRows)
private def box12415_10_gram12_left : Option (Grid 12) := box12415_10_gram12_leftRows.map Grid.ofRows
private theorem box12415_10_gram12_left_eq : splitChild? row12415Orientation.signs box12415_10_gram12_run64 0 0 3 5 (-80578698660893) false = box12415_10_gram12_left := by decide +kernel

private def box12415_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram12_run64 0 0 3 5 (-80578698660893) true).map Grid.toRows)
private def box12415_10_gram12_right : Option (Grid 12) := box12415_10_gram12_rightRows.map Grid.ofRows
private theorem box12415_10_gram12_right_eq : splitChild? row12415Orientation.signs box12415_10_gram12_run64 0 0 3 5 (-80578698660893) true = box12415_10_gram12_right := by decide +kernel

private def box12415_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram12_left.bind (run row12415Orientation.signs 14 0xa172a16261527132a271a26165412130612032107285875382532153))).map Grid.toRows)
private def box12415_10_gram13_run0 : Option (Grid 12) := box12415_10_gram13_run0Rows.map Grid.ofRows
private theorem box12415_10_gram13_run0_eq : (box12415_10_gram12_left.bind (run row12415Orientation.signs 14 0xa172a16261527132a271a26165412130612032107285875382532153)) = box12415_10_gram13_run0 := by decide +kernel

private theorem box12415_10_gram13_run : box12415_10_gram12_left.bind (run row12415Orientation.signs 14 0xa172a16261527132a271a26165412130612032107285875382532153) = box12415_10_gram13_run0 :=
  box12415_10_gram13_run0_eq

def box12415_10_gram13 : Tree 12 := .close 14 0xa172a16261527132a271a26165412130612032107285875382532153
private theorem box12415_10_gram13_checked : box12415_10_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12415_10_gram13_run (by decide +kernel)

private def box12415_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram12_right.bind (run row12415Orientation.signs 30 0xa372a362a271a2616321213061203210a1946154215442637153637291726532713276a1632192b67285615482536372653271329651652161203210))).map Grid.toRows)
private def box12415_10_gram14_run0 : Option (Grid 12) := box12415_10_gram14_run0Rows.map Grid.ofRows
private theorem box12415_10_gram14_run0_eq : (box12415_10_gram12_right.bind (run row12415Orientation.signs 30 0xa372a362a271a2616321213061203210a1946154215442637153637291726532713276a1632192b67285615482536372653271329651652161203210)) = box12415_10_gram14_run0 := by decide +kernel

private theorem box12415_10_gram14_run : box12415_10_gram12_right.bind (run row12415Orientation.signs 30 0xa372a362a271a2616321213061203210a1946154215442637153637291726532713276a1632192b67285615482536372653271329651652161203210) = box12415_10_gram14_run0 :=
  box12415_10_gram14_run0_eq

def box12415_10_gram14 : Tree 12 := .close 30 0xa372a362a271a2616321213061203210a1946154215442637153637291726532713276a1632192b67285615482536372653271329651652161203210
private theorem box12415_10_gram14_checked : box12415_10_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box12415_10_gram14_run (by decide +kernel)

def box12415_10_gram12 : Tree 12 := .split 95 0x728595a46154a5738253a37263729172634276a1a561a2616521a321432121306120321092b661547132a26196514251652121303210728595a46154a5738253a37291726521a3212130321092b66154a561a261965165212130612032106154653265212130321063729172634276a142514321213061203210a2b6728582536043634271324251403143212130321092b67285825321303210638421542130321042b66543b243824342512130321063b4b38443212130321021534251 3 5 (-80578698660893) box12415_10_gram13 box12415_10_gram14
private theorem box12415_10_gram12_checked : box12415_10_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_10_gram12_run box12415_10_gram12_left_eq box12415_10_gram12_right_eq box12415_10_gram13_checked box12415_10_gram14_checked

def box12415_10_gram8 : Tree 12 := .split 1 0x8753 1 5 (93864307418536) box12415_10_gram9 box12415_10_gram12
private theorem box12415_10_gram8_checked : box12415_10_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_10_gram8_run box12415_10_gram8_left_eq box12415_10_gram8_right_eq box12415_10_gram9_checked box12415_10_gram12_checked

def box12415_10_gram6 : Tree 12 := .split 8 0x42512130321021303210213032102153 3 5 (-91813294620221) box12415_10_gram7 box12415_10_gram8
private theorem box12415_10_gram6_checked : box12415_10_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_10_gram6_run box12415_10_gram6_left_eq box12415_10_gram6_right_eq box12415_10_gram7_checked box12415_10_gram8_checked

def box12415_10_gram4 : Tree 12 := .split 2 0x87534253 1 5 (72108931745805) box12415_10_gram5 box12415_10_gram6
private theorem box12415_10_gram4_checked : box12415_10_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_10_gram4_run box12415_10_gram4_left_eq box12415_10_gram4_right_eq box12415_10_gram5_checked box12415_10_gram6_checked

private def box12415_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram3_right.bind (run row12415Orientation.signs 5 0x87535387875353878753))).map Grid.toRows)
private def box12415_10_gram15_run0 : Option (Grid 12) := box12415_10_gram15_run0Rows.map Grid.ofRows
private theorem box12415_10_gram15_run0_eq : (box12415_10_gram3_right.bind (run row12415Orientation.signs 5 0x87535387875353878753)) = box12415_10_gram15_run0 := by decide +kernel

private theorem box12415_10_gram15_run : box12415_10_gram3_right.bind (run row12415Orientation.signs 5 0x87535387875353878753) = box12415_10_gram15_run0 :=
  box12415_10_gram15_run0_eq

def box12415_10_gram15 : Tree 12 := .close 5 0x87535387875353878753
private theorem box12415_10_gram15_checked : box12415_10_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12415_10_gram15_run (by decide +kernel)

def box12415_10_gram3 : Tree 12 := .split 7 0xb4a998b4ba94ba6496bab4a9ba94 3 5 (-69344102701564) box12415_10_gram4 box12415_10_gram15
private theorem box12415_10_gram3_checked : box12415_10_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_10_gram3_run box12415_10_gram3_left_eq box12415_10_gram3_right_eq box12415_10_gram4_checked box12415_10_gram15_checked

private theorem box12415_10_gram16_run : box12415_10_gram2_right.bind (run row12415Orientation.signs 0 0x0) = box12415_10_gram2_right :=
  run_from_zero row12415Orientation.signs 0 box12415_10_gram2_right

private def box12415_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram2_right 0 0 3 5 (-69344102701564) false).map Grid.toRows)
private def box12415_10_gram16_left : Option (Grid 12) := box12415_10_gram16_leftRows.map Grid.ofRows
private theorem box12415_10_gram16_left_eq : splitChild? row12415Orientation.signs box12415_10_gram2_right 0 0 3 5 (-69344102701564) false = box12415_10_gram16_left := by decide +kernel

private def box12415_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_10_gram2_right 0 0 3 5 (-69344102701564) true).map Grid.toRows)
private def box12415_10_gram16_right : Option (Grid 12) := box12415_10_gram16_rightRows.map Grid.ofRows
private theorem box12415_10_gram16_right_eq : splitChild? row12415Orientation.signs box12415_10_gram2_right 0 0 3 5 (-69344102701564) true = box12415_10_gram16_right := by decide +kernel

private def box12415_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram16_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_10_gram17_run0 : Option (Grid 12) := box12415_10_gram17_run0Rows.map Grid.ofRows
private theorem box12415_10_gram17_run0_eq : (box12415_10_gram16_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_10_gram17_run0 := by decide +kernel

private theorem box12415_10_gram17_run : box12415_10_gram16_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_10_gram17_run0 :=
  box12415_10_gram17_run0_eq

def box12415_10_gram17 : Tree 12 := .close 2 0x31202153
private theorem box12415_10_gram17_checked : box12415_10_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_10_gram17_run (by decide +kernel)

private def box12415_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_10_gram16_right.bind (run row12415Orientation.signs 5 0x87535387875353878753))).map Grid.toRows)
private def box12415_10_gram18_run0 : Option (Grid 12) := box12415_10_gram18_run0Rows.map Grid.ofRows
private theorem box12415_10_gram18_run0_eq : (box12415_10_gram16_right.bind (run row12415Orientation.signs 5 0x87535387875353878753)) = box12415_10_gram18_run0 := by decide +kernel

private theorem box12415_10_gram18_run : box12415_10_gram16_right.bind (run row12415Orientation.signs 5 0x87535387875353878753) = box12415_10_gram18_run0 :=
  box12415_10_gram18_run0_eq

def box12415_10_gram18 : Tree 12 := .close 5 0x87535387875353878753
private theorem box12415_10_gram18_checked : box12415_10_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box12415_10_gram18_run (by decide +kernel)

def box12415_10_gram16 : Tree 12 := .split 0 0x0 3 5 (-69344102701564) box12415_10_gram17 box12415_10_gram18
private theorem box12415_10_gram16_checked : box12415_10_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_10_gram16_run box12415_10_gram16_left_eq box12415_10_gram16_right_eq box12415_10_gram17_checked box12415_10_gram18_checked

def box12415_10_gram2 : Tree 12 := .split 36 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64 1 5 (115619683091268) box12415_10_gram3 box12415_10_gram16
private theorem box12415_10_gram2_checked : box12415_10_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_10_gram2_run box12415_10_gram2_left_eq box12415_10_gram2_right_eq box12415_10_gram3_checked box12415_10_gram16_checked

def box12415_10_gram0 : Tree 12 := .split 30 0xb4a9ba94ba64b4a9ba94ba642130b4a9ba94ba643270b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a992a761a4ba648143a37263724381 3 5 (-114282486538878) box12415_10_gram1 box12415_10_gram2
private theorem box12415_10_gram0_checked : box12415_10_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_10_start = true :=
  Tree.checkToFrom_split_eq box12415_10_gram0_run box12415_10_gram0_left_eq box12415_10_gram0_right_eq box12415_10_gram1_checked box12415_10_gram2_checked

def box12415_10 : CoherenceTree 12 := .box box12415_10_gram0

theorem box12415_10_checked : box12415_10.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12415_10_gram0)
    box12415_10_start_eq box12415_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
