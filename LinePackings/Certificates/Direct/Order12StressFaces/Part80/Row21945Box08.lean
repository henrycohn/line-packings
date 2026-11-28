module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21945_8_start : Option (Grid 12) := box21945_8_startRows.map Grid.ofRows
private theorem box21945_8_start_eq : (some (angleStart row21945Pattern row21945Cuts (208959985835573, 209329421742506))) = box21945_8_start := by decide +kernel

private def box21945_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_start.bind (run row21945Orientation.signs 8 0x21303210a26470642153325185312130))).map Grid.toRows)
private def box21945_8_gram0_run0 : Option (Grid 12) := box21945_8_gram0_run0Rows.map Grid.ofRows
private theorem box21945_8_gram0_run0_eq : (box21945_8_start.bind (run row21945Orientation.signs 8 0x21303210a26470642153325185312130)) = box21945_8_gram0_run0 := by decide +kernel

private theorem box21945_8_gram0_run : box21945_8_start.bind (run row21945Orientation.signs 8 0x21303210a26470642153325185312130) = box21945_8_gram0_run0 :=
  box21945_8_gram0_run0_eq

private def box21945_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram0_run0 0 0 1 2 (87770976276714) false).map Grid.toRows)
private def box21945_8_gram0_left : Option (Grid 12) := box21945_8_gram0_leftRows.map Grid.ofRows
private theorem box21945_8_gram0_left_eq : splitChild? row21945Orientation.signs box21945_8_gram0_run0 0 0 1 2 (87770976276714) false = box21945_8_gram0_left := by decide +kernel

private def box21945_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram0_run0 0 0 1 2 (87770976276714) true).map Grid.toRows)
private def box21945_8_gram0_right : Option (Grid 12) := box21945_8_gram0_rightRows.map Grid.ofRows
private theorem box21945_8_gram0_right_eq : splitChild? row21945Orientation.signs box21945_8_gram0_run0 0 0 1 2 (87770976276714) true = box21945_8_gram0_right := by decide +kernel

private def box21945_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram0_left.bind (run row21945Orientation.signs 5 0x54324321215361723251))).map Grid.toRows)
private def box21945_8_gram1_run0 : Option (Grid 12) := box21945_8_gram1_run0Rows.map Grid.ofRows
private theorem box21945_8_gram1_run0_eq : (box21945_8_gram0_left.bind (run row21945Orientation.signs 5 0x54324321215361723251)) = box21945_8_gram1_run0 := by decide +kernel

private theorem box21945_8_gram1_run : box21945_8_gram0_left.bind (run row21945Orientation.signs 5 0x54324321215361723251) = box21945_8_gram1_run0 :=
  box21945_8_gram1_run0_eq

private def box21945_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram1_run0 0 0 1 2 (72778510400112) false).map Grid.toRows)
private def box21945_8_gram1_left : Option (Grid 12) := box21945_8_gram1_leftRows.map Grid.ofRows
private theorem box21945_8_gram1_left_eq : splitChild? row21945Orientation.signs box21945_8_gram1_run0 0 0 1 2 (72778510400112) false = box21945_8_gram1_left := by decide +kernel

private def box21945_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram1_run0 0 0 1 2 (72778510400112) true).map Grid.toRows)
private def box21945_8_gram1_right : Option (Grid 12) := box21945_8_gram1_rightRows.map Grid.ofRows
private theorem box21945_8_gram1_right_eq : splitChild? row21945Orientation.signs box21945_8_gram1_run0 0 0 1 2 (72778510400112) true = box21945_8_gram1_right := by decide +kernel

private def box21945_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram1_left.bind (run row21945Orientation.signs 4 0x4210403232514321))).map Grid.toRows)
private def box21945_8_gram2_run0 : Option (Grid 12) := box21945_8_gram2_run0Rows.map Grid.ofRows
private theorem box21945_8_gram2_run0_eq : (box21945_8_gram1_left.bind (run row21945Orientation.signs 4 0x4210403232514321)) = box21945_8_gram2_run0 := by decide +kernel

private theorem box21945_8_gram2_run : box21945_8_gram1_left.bind (run row21945Orientation.signs 4 0x4210403232514321) = box21945_8_gram2_run0 :=
  box21945_8_gram2_run0_eq

def box21945_8_gram2 : Tree 12 := .close 4 0x4210403232514321
private theorem box21945_8_gram2_checked : box21945_8_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_8_gram2_run (by decide +kernel)

private def box21945_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram1_right.bind (run row21945Orientation.signs 32 0xa5b9a9409543904381328671827194609510a086a974a054904397609460a5869043853281328032867185718271946071649173a74360726542734261427042405154215321432150213210))).map Grid.toRows)
private def box21945_8_gram3_run0 : Option (Grid 12) := box21945_8_gram3_run0Rows.map Grid.ofRows
private theorem box21945_8_gram3_run0_eq : (box21945_8_gram1_right.bind (run row21945Orientation.signs 32 0xa5b9a9409543904381328671827194609510a086a974a054904397609460a5869043853281328032867185718271946071649173a74360726542734261427042405154215321432150213210)) = box21945_8_gram3_run0 := by decide +kernel

private def box21945_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram3_run0.bind (run row21945Orientation.signs 6 0xa5b9a9409543904381328671))).map Grid.toRows)
private def box21945_8_gram3_run32 : Option (Grid 12) := box21945_8_gram3_run32Rows.map Grid.ofRows
private theorem box21945_8_gram3_run32_eq : (box21945_8_gram3_run0.bind (run row21945Orientation.signs 6 0xa5b9a9409543904381328671)) = box21945_8_gram3_run32 := by decide +kernel

private theorem box21945_8_gram3_run : box21945_8_gram1_right.bind (run row21945Orientation.signs 38 0xa5b9a9409543904381328671827194609510a086a974a054904397609460a5869043853281328032867185718271946071649173a74360726542734261427042405154215321432150213210) = box21945_8_gram3_run32 :=
  run_from_eq row21945Orientation.signs 32 6 0xa5b9a9409543904381328671827194609510a086a974a054904397609460a5869043853281328032867185718271946071649173a74360726542734261427042405154215321432150213210 box21945_8_gram3_run0_eq (box21945_8_gram3_run32_eq)

private def box21945_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram3_run32 0 0 1 2 (80274743338413) false).map Grid.toRows)
private def box21945_8_gram3_left : Option (Grid 12) := box21945_8_gram3_leftRows.map Grid.ofRows
private theorem box21945_8_gram3_left_eq : splitChild? row21945Orientation.signs box21945_8_gram3_run32 0 0 1 2 (80274743338413) false = box21945_8_gram3_left := by decide +kernel

private def box21945_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram3_run32 0 0 1 2 (80274743338413) true).map Grid.toRows)
private def box21945_8_gram3_right : Option (Grid 12) := box21945_8_gram3_rightRows.map Grid.ofRows
private theorem box21945_8_gram3_right_eq : splitChild? row21945Orientation.signs box21945_8_gram3_run32 0 0 1 2 (80274743338413) true = box21945_8_gram3_right := by decide +kernel

private def box21945_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram3_left.bind (run row21945Orientation.signs 22 0x40a9a096a9b595439460a5b9a586a9b5a974a054a74395439043654273428532827154215321432140213210))).map Grid.toRows)
private def box21945_8_gram4_run0 : Option (Grid 12) := box21945_8_gram4_run0Rows.map Grid.ofRows
private theorem box21945_8_gram4_run0_eq : (box21945_8_gram3_left.bind (run row21945Orientation.signs 22 0x40a9a096a9b595439460a5b9a586a9b5a974a054a74395439043654273428532827154215321432140213210)) = box21945_8_gram4_run0 := by decide +kernel

private theorem box21945_8_gram4_run : box21945_8_gram3_left.bind (run row21945Orientation.signs 22 0x40a9a096a9b595439460a5b9a586a9b5a974a054a74395439043654273428532827154215321432140213210) = box21945_8_gram4_run0 :=
  box21945_8_gram4_run0_eq

def box21945_8_gram4 : Tree 12 := .close 22 0x40a9a096a9b595439460a5b9a586a9b5a974a054a74395439043654273428532827154215321432140213210
private theorem box21945_8_gram4_checked : box21945_8_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box21945_8_gram4_run (by decide +kernel)

private def box21945_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram3_right.bind (run row21945Orientation.signs 32 0x40a9a096a9b5a974a054a753954390439760946095baa5b9a586a9b5a974a74395439043657260726542a34273427042853275328271542173215321432140213210))).map Grid.toRows)
private def box21945_8_gram5_run0 : Option (Grid 12) := box21945_8_gram5_run0Rows.map Grid.ofRows
private theorem box21945_8_gram5_run0_eq : (box21945_8_gram3_right.bind (run row21945Orientation.signs 32 0x40a9a096a9b5a974a054a753954390439760946095baa5b9a586a9b5a974a74395439043657260726542a34273427042853275328271542173215321432140213210)) = box21945_8_gram5_run0 := by decide +kernel

private def box21945_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram5_run0.bind (run row21945Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box21945_8_gram5_run32 : Option (Grid 12) := box21945_8_gram5_run32Rows.map Grid.ofRows
private theorem box21945_8_gram5_run32_eq : (box21945_8_gram5_run0.bind (run row21945Orientation.signs 1 0x40a9)) = box21945_8_gram5_run32 := by decide +kernel

private theorem box21945_8_gram5_run : box21945_8_gram3_right.bind (run row21945Orientation.signs 33 0x40a9a096a9b5a974a054a753954390439760946095baa5b9a586a9b5a974a74395439043657260726542a34273427042853275328271542173215321432140213210) = box21945_8_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 1 0x40a9a096a9b5a974a054a753954390439760946095baa5b9a586a9b5a974a74395439043657260726542a34273427042853275328271542173215321432140213210 box21945_8_gram5_run0_eq (box21945_8_gram5_run32_eq)

def box21945_8_gram5 : Tree 12 := .close 33 0x40a9a096a9b5a974a054a753954390439760946095baa5b9a586a9b5a974a74395439043657260726542a34273427042853275328271542173215321432140213210
private theorem box21945_8_gram5_checked : box21945_8_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box21945_8_gram5_run (by decide +kernel)

def box21945_8_gram3 : Tree 12 := .split 38 0xa5b9a9409543904381328671827194609510a086a974a054904397609460a5869043853281328032867185718271946071649173a74360726542734261427042405154215321432150213210 1 2 (80274743338413) box21945_8_gram4 box21945_8_gram5
private theorem box21945_8_gram3_checked : box21945_8_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box21945_8_gram3_run box21945_8_gram3_left_eq box21945_8_gram3_right_eq box21945_8_gram4_checked box21945_8_gram5_checked

def box21945_8_gram1 : Tree 12 := .split 5 0x54324321215361723251 1 2 (72778510400112) box21945_8_gram2 box21945_8_gram3
private theorem box21945_8_gram1_checked : box21945_8_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_8_gram1_run box21945_8_gram1_left_eq box21945_8_gram1_right_eq box21945_8_gram2_checked box21945_8_gram3_checked

private def box21945_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram0_right.bind (run row21945Orientation.signs 28 0x8132537182718231946021303210607271427042813282714031213032108132827182314321213032102130321061727142713221303210))).map Grid.toRows)
private def box21945_8_gram6_run0 : Option (Grid 12) := box21945_8_gram6_run0Rows.map Grid.ofRows
private theorem box21945_8_gram6_run0_eq : (box21945_8_gram0_right.bind (run row21945Orientation.signs 28 0x8132537182718231946021303210607271427042813282714031213032108132827182314321213032102130321061727142713221303210)) = box21945_8_gram6_run0 := by decide +kernel

private theorem box21945_8_gram6_run : box21945_8_gram0_right.bind (run row21945Orientation.signs 28 0x8132537182718231946021303210607271427042813282714031213032108132827182314321213032102130321061727142713221303210) = box21945_8_gram6_run0 :=
  box21945_8_gram6_run0_eq

private def box21945_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram6_run0 0 0 1 2 (97519917449560) false).map Grid.toRows)
private def box21945_8_gram6_left : Option (Grid 12) := box21945_8_gram6_leftRows.map Grid.ofRows
private theorem box21945_8_gram6_left_eq : splitChild? row21945Orientation.signs box21945_8_gram6_run0 0 0 1 2 (97519917449560) false = box21945_8_gram6_left := by decide +kernel

private def box21945_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_8_gram6_run0 0 0 1 2 (97519917449560) true).map Grid.toRows)
private def box21945_8_gram6_right : Option (Grid 12) := box21945_8_gram6_rightRows.map Grid.ofRows
private theorem box21945_8_gram6_right_eq : splitChild? row21945Orientation.signs box21945_8_gram6_run0 0 0 1 2 (97519917449560) true = box21945_8_gram6_right := by decide +kernel

private def box21945_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram6_left.bind (run row21945Orientation.signs 32 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a974957390437532813286719571857165715371827197619460a78491739163904363726072734271426142704275328432813282718231732153214321502140213210))).map Grid.toRows)
private def box21945_8_gram7_run0 : Option (Grid 12) := box21945_8_gram7_run0Rows.map Grid.ofRows
private theorem box21945_8_gram7_run0_eq : (box21945_8_gram6_left.bind (run row21945Orientation.signs 32 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a974957390437532813286719571857165715371827197619460a78491739163904363726072734271426142704275328432813282718231732153214321502140213210)) = box21945_8_gram7_run0 := by decide +kernel

private def box21945_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram7_run0.bind (run row21945Orientation.signs 16 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a9749573))).map Grid.toRows)
private def box21945_8_gram7_run32 : Option (Grid 12) := box21945_8_gram7_run32Rows.map Grid.ofRows
private theorem box21945_8_gram7_run32_eq : (box21945_8_gram7_run0.bind (run row21945Orientation.signs 16 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a9749573)) = box21945_8_gram7_run32 := by decide +kernel

private theorem box21945_8_gram7_run : box21945_8_gram6_left.bind (run row21945Orientation.signs 48 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a974957390437532813286719571857165715371827197619460a78491739163904363726072734271426142704275328432813282718231732153214321502140213210) = box21945_8_gram7_run32 :=
  run_from_eq row21945Orientation.signs 32 16 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a974957390437532813286719571857165715371827197619460a78491739163904363726072734271426142704275328432813282718231732153214321502140213210 box21945_8_gram7_run0_eq (box21945_8_gram7_run32_eq)

def box21945_8_gram7 : Tree 12 := .close 48 0x40a9a096a9b5a974957375325371a0519760946095baa5b9a586a186a974957390437532813286719571857165715371827197619460a78491739163904363726072734271426142704275328432813282718231732153214321502140213210
private theorem box21945_8_gram7_checked : box21945_8_gram7.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box21945_8_gram7_run (by decide +kernel)

private def box21945_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram6_right.bind (run row21945Orientation.signs 32 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674a7839583a57395738573827391739863946391638063a7438472637260728642a342714261427042753284328132827185318231403173215321432121303210))).map Grid.toRows)
private def box21945_8_gram8_run0 : Option (Grid 12) := box21945_8_gram8_run0Rows.map Grid.ofRows
private theorem box21945_8_gram8_run0_eq : (box21945_8_gram6_right.bind (run row21945Orientation.signs 32 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674a7839583a57395738573827391739863946391638063a7438472637260728642a342714261427042753284328132827185318231403173215321432121303210)) = box21945_8_gram8_run0 := by decide +kernel

private def box21945_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram8_run0.bind (run row21945Orientation.signs 32 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674))).map Grid.toRows)
private def box21945_8_gram8_run32 : Option (Grid 12) := box21945_8_gram8_run32Rows.map Grid.ofRows
private theorem box21945_8_gram8_run32_eq : (box21945_8_gram8_run0.bind (run row21945Orientation.signs 32 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674)) = box21945_8_gram8_run32 := by decide +kernel

private def box21945_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_8_gram8_run32.bind (run row21945Orientation.signs 1 0xa096))).map Grid.toRows)
private def box21945_8_gram8_run64 : Option (Grid 12) := box21945_8_gram8_run64Rows.map Grid.ofRows
private theorem box21945_8_gram8_run64_eq : (box21945_8_gram8_run32.bind (run row21945Orientation.signs 1 0xa096)) = box21945_8_gram8_run64 := by decide +kernel

private theorem box21945_8_gram8_run : box21945_8_gram6_right.bind (run row21945Orientation.signs 65 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674a7839583a57395738573827391739863946391638063a7438472637260728642a342714261427042753284328132827185318231403173215321432121303210) = box21945_8_gram8_run64 :=
  run_from_eq row21945Orientation.signs 32 33 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674a7839583a57395738573827391739863946391638063a7438472637260728642a342714261427042753284328132827185318231403173215321432121303210 box21945_8_gram8_run0_eq (run_from_eq row21945Orientation.signs 32 1 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674 box21945_8_gram8_run32_eq (box21945_8_gram8_run64_eq))

def box21945_8_gram8 : Tree 12 := .close 65 0xa096a086a9b5a6749083957380739863867263727042a5327532987153718271976182314031732153214321a24021303210a5b9a086a9b57385a784a284a974a674a7839583a57395738573827391739863946391638063a7438472637260728642a342714261427042753284328132827185318231403173215321432121303210
private theorem box21945_8_gram8_checked : box21945_8_gram8.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box21945_8_gram8_run (by decide +kernel)

def box21945_8_gram6 : Tree 12 := .split 28 0x8132537182718231946021303210607271427042813282714031213032108132827182314321213032102130321061727142713221303210 1 2 (97519917449560) box21945_8_gram7 box21945_8_gram8
private theorem box21945_8_gram6_checked : box21945_8_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_8_gram6_run box21945_8_gram6_left_eq box21945_8_gram6_right_eq box21945_8_gram7_checked box21945_8_gram8_checked

def box21945_8_gram0 : Tree 12 := .split 8 0x21303210a26470642153325185312130 1 2 (87770976276714) box21945_8_gram1 box21945_8_gram6
private theorem box21945_8_gram0_checked : box21945_8_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_8_start = true :=
  Tree.checkToFrom_split_eq box21945_8_gram0_run box21945_8_gram0_left_eq box21945_8_gram0_right_eq box21945_8_gram1_checked box21945_8_gram6_checked

def box21945_8 : CoherenceTree 12 := .box box21945_8_gram0

theorem box21945_8_checked : box21945_8.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21945_8_gram0)
    box21945_8_start_eq box21945_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
