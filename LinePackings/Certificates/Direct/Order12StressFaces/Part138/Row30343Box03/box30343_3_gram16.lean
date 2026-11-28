module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03.Bounds

/-! # Gram checks for row 30343 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_3_gram16_run : box30343_3_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_3_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_3_gram0_right

private def box30343_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram0_right 0 0 1 7 (-13988921254741) false).map Grid.toRows)
private def box30343_3_gram16_left : Option (Grid 12) := box30343_3_gram16_leftRows.map Grid.ofRows
private theorem box30343_3_gram16_left_eq : splitChild? row30343Orientation.signs box30343_3_gram0_right 0 0 1 7 (-13988921254741) false = box30343_3_gram16_left := by decide +kernel

private def box30343_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram0_right 0 0 1 7 (-13988921254741) true).map Grid.toRows)
private def box30343_3_gram16_right : Option (Grid 12) := box30343_3_gram16_rightRows.map Grid.ofRows
private theorem box30343_3_gram16_right_eq : splitChild? row30343Orientation.signs box30343_3_gram0_right 0 0 1 7 (-13988921254741) true = box30343_3_gram16_right := by decide +kernel

private theorem box30343_3_gram17_run : box30343_3_gram16_left.bind (run row30343Orientation.signs 0 0x0) = box30343_3_gram16_left :=
  run_from_zero row30343Orientation.signs 0 box30343_3_gram16_left

private def box30343_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram16_left 0 0 4 7 (-69999892331680) false).map Grid.toRows)
private def box30343_3_gram17_left : Option (Grid 12) := box30343_3_gram17_leftRows.map Grid.ofRows
private theorem box30343_3_gram17_left_eq : splitChild? row30343Orientation.signs box30343_3_gram16_left 0 0 4 7 (-69999892331680) false = box30343_3_gram17_left := by decide +kernel

private def box30343_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram16_left 0 0 4 7 (-69999892331680) true).map Grid.toRows)
private def box30343_3_gram17_right : Option (Grid 12) := box30343_3_gram17_rightRows.map Grid.ofRows
private theorem box30343_3_gram17_right_eq : splitChild? row30343Orientation.signs box30343_3_gram16_left 0 0 4 7 (-69999892331680) true = box30343_3_gram17_right := by decide +kernel

private def box30343_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram17_left.bind (run row30343Orientation.signs 32 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b07454b17251a0414031213074ba64a943b864a83197b387a9b497b487b475b4a89487949184ba74b17474baa9b497b481b4ba74b17474baa9b881a461a4ba74a174))).map Grid.toRows)
private def box30343_3_gram18_run0 : Option (Grid 12) := box30343_3_gram18_run0Rows.map Grid.ofRows
private theorem box30343_3_gram18_run0_eq : (box30343_3_gram17_left.bind (run row30343Orientation.signs 32 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b07454b17251a0414031213074ba64a943b864a83197b387a9b497b487b475b4a89487949184ba74b17474baa9b497b481b4ba74b17474baa9b881a461a4ba74a174)) = box30343_3_gram18_run0 := by decide +kernel

private def box30343_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram18_run0.bind (run row30343Orientation.signs 20 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b074))).map Grid.toRows)
private def box30343_3_gram18_run32 : Option (Grid 12) := box30343_3_gram18_run32Rows.map Grid.ofRows
private theorem box30343_3_gram18_run32_eq : (box30343_3_gram18_run0.bind (run row30343Orientation.signs 20 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b074)) = box30343_3_gram18_run32 := by decide +kernel

private theorem box30343_3_gram18_run : box30343_3_gram17_left.bind (run row30343Orientation.signs 52 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b07454b17251a0414031213074ba64a943b864a83197b387a9b497b487b475b4a89487949184ba74b17474baa9b497b481b4ba74b17474baa9b881a461a4ba74a174) = box30343_3_gram18_run32 :=
  run_from_eq row30343Orientation.signs 32 20 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b07454b17251a0414031213074ba64a943b864a83197b387a9b497b487b475b4a89487949184ba74b17474baa9b497b481b4ba74b17474baa9b881a461a4ba74a174 box30343_3_gram18_run0_eq (box30343_3_gram18_run32_eq)

private def box30343_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram18_run32 0 0 1 7 (-44279350958268) false).map Grid.toRows)
private def box30343_3_gram18_left : Option (Grid 12) := box30343_3_gram18_leftRows.map Grid.ofRows
private theorem box30343_3_gram18_left_eq : splitChild? row30343Orientation.signs box30343_3_gram18_run32 0 0 1 7 (-44279350958268) false = box30343_3_gram18_left := by decide +kernel

private def box30343_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram18_run32 0 0 1 7 (-44279350958268) true).map Grid.toRows)
private def box30343_3_gram18_right : Option (Grid 12) := box30343_3_gram18_rightRows.map Grid.ofRows
private theorem box30343_3_gram18_right_eq : splitChild? row30343Orientation.signs box30343_3_gram18_run32 0 0 1 7 (-44279350958268) true = box30343_3_gram18_right := by decide +kernel

private def box30343_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram18_left.bind (run row30343Orientation.signs 32 0x70a6a096a0b5a0b4b0746074507470934093906250626032769163919231903161306320321060b42193b0436052b041904150414031321064a943b865a8619731972197b38792a6a9b497b487b4a5b4a894b6946184ba7472512130))).map Grid.toRows)
private def box30343_3_gram19_run0 : Option (Grid 12) := box30343_3_gram19_run0Rows.map Grid.ofRows
private theorem box30343_3_gram19_run0_eq : (box30343_3_gram18_left.bind (run row30343Orientation.signs 32 0x70a6a096a0b5a0b4b0746074507470934093906250626032769163919231903161306320321060b42193b0436052b041904150414031321064a943b865a8619731972197b38792a6a9b497b487b4a5b4a894b6946184ba7472512130)) = box30343_3_gram19_run0 := by decide +kernel

private def box30343_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram19_run0.bind (run row30343Orientation.signs 14 0x70a6a096a0b5a0b4b074607450747093409390625062603276916391))).map Grid.toRows)
private def box30343_3_gram19_run32 : Option (Grid 12) := box30343_3_gram19_run32Rows.map Grid.ofRows
private theorem box30343_3_gram19_run32_eq : (box30343_3_gram19_run0.bind (run row30343Orientation.signs 14 0x70a6a096a0b5a0b4b074607450747093409390625062603276916391)) = box30343_3_gram19_run32 := by decide +kernel

private theorem box30343_3_gram19_run : box30343_3_gram18_left.bind (run row30343Orientation.signs 46 0x70a6a096a0b5a0b4b0746074507470934093906250626032769163919231903161306320321060b42193b0436052b041904150414031321064a943b865a8619731972197b38792a6a9b497b487b4a5b4a894b6946184ba7472512130) = box30343_3_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 14 0x70a6a096a0b5a0b4b0746074507470934093906250626032769163919231903161306320321060b42193b0436052b041904150414031321064a943b865a8619731972197b38792a6a9b497b487b4a5b4a894b6946184ba7472512130 box30343_3_gram19_run0_eq (box30343_3_gram19_run32_eq)

def box30343_3_gram19 : Tree 12 := .close 46 0x70a6a096a0b5a0b4b0746074507470934093906250626032769163919231903161306320321060b42193b0436052b041904150414031321064a943b865a8619731972197b38792a6a9b497b487b4a5b4a894b6946184ba7472512130
private theorem box30343_3_gram19_checked : box30343_3_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram19_run (by decide +kernel)

private def box30343_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram18_right.bind (run row30343Orientation.signs 20 0x504353925362506295326032329153419231403121305320321065a831972197a5b495b454717251))).map Grid.toRows)
private def box30343_3_gram20_run0 : Option (Grid 12) := box30343_3_gram20_run0Rows.map Grid.ofRows
private theorem box30343_3_gram20_run0_eq : (box30343_3_gram18_right.bind (run row30343Orientation.signs 20 0x504353925362506295326032329153419231403121305320321065a831972197a5b495b454717251)) = box30343_3_gram20_run0 := by decide +kernel

private theorem box30343_3_gram20_run : box30343_3_gram18_right.bind (run row30343Orientation.signs 20 0x504353925362506295326032329153419231403121305320321065a831972197a5b495b454717251) = box30343_3_gram20_run0 :=
  box30343_3_gram20_run0_eq

def box30343_3_gram20 : Tree 12 := .close 20 0x504353925362506295326032329153419231403121305320321065a831972197a5b495b454717251
private theorem box30343_3_gram20_checked : box30343_3_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram20_run (by decide +kernel)

def box30343_3_gram18 : Tree 12 := .split 52 0x74ba64a976a864a83197219792a6a296a9b497b49184ba7474ba81b476a4a8946394ba74b174b07454b17251a0414031213074ba64a943b864a83197b387a9b497b487b475b4a89487949184ba74b17474baa9b497b481b4ba74b17474baa9b881a461a4ba74a174 1 7 (-44279350958268) box30343_3_gram19 box30343_3_gram20
private theorem box30343_3_gram18_checked : box30343_3_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram18_run box30343_3_gram18_left_eq box30343_3_gram18_right_eq box30343_3_gram19_checked box30343_3_gram20_checked

private def box30343_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram17_right.bind (run row30343Orientation.signs 8 0x75b454b143b8b38787b48794ba74b174))).map Grid.toRows)
private def box30343_3_gram21_run0 : Option (Grid 12) := box30343_3_gram21_run0Rows.map Grid.ofRows
private theorem box30343_3_gram21_run0_eq : (box30343_3_gram17_right.bind (run row30343Orientation.signs 8 0x75b454b143b8b38787b48794ba74b174)) = box30343_3_gram21_run0 := by decide +kernel

private theorem box30343_3_gram21_run : box30343_3_gram17_right.bind (run row30343Orientation.signs 8 0x75b454b143b8b38787b48794ba74b174) = box30343_3_gram21_run0 :=
  box30343_3_gram21_run0_eq

private def box30343_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram21_run0 0 0 1 7 (-44279350958268) false).map Grid.toRows)
private def box30343_3_gram21_left : Option (Grid 12) := box30343_3_gram21_leftRows.map Grid.ofRows
private theorem box30343_3_gram21_left_eq : splitChild? row30343Orientation.signs box30343_3_gram21_run0 0 0 1 7 (-44279350958268) false = box30343_3_gram21_left := by decide +kernel

private def box30343_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram21_run0 0 0 1 7 (-44279350958268) true).map Grid.toRows)
private def box30343_3_gram21_right : Option (Grid 12) := box30343_3_gram21_rightRows.map Grid.ofRows
private theorem box30343_3_gram21_right_eq : splitChild? row30343Orientation.signs box30343_3_gram21_run0 0 0 1 7 (-44279350958268) true = box30343_3_gram21_right := by decide +kernel

private def box30343_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram21_left.bind (run row30343Orientation.signs 32 0x5084807360527051508680736052705150414031438553105041403165a8319782b521b5b2954385a5b495b485b491b4b1545471531075b4547150414031319775b491b4b154547175b4547175b4547175b4547175b49571547153b775b4b1745471))).map Grid.toRows)
private def box30343_3_gram22_run0 : Option (Grid 12) := box30343_3_gram22_run0Rows.map Grid.ofRows
private theorem box30343_3_gram22_run0_eq : (box30343_3_gram21_left.bind (run row30343Orientation.signs 32 0x5084807360527051508680736052705150414031438553105041403165a8319782b521b5b2954385a5b495b485b491b4b1545471531075b4547150414031319775b491b4b154547175b4547175b4547175b4547175b49571547153b775b4b1745471)) = box30343_3_gram22_run0 := by decide +kernel

private def box30343_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram22_run0.bind (run row30343Orientation.signs 17 0x5084807360527051508680736052705150414031438553105041403165a8319782b5))).map Grid.toRows)
private def box30343_3_gram22_run32 : Option (Grid 12) := box30343_3_gram22_run32Rows.map Grid.ofRows
private theorem box30343_3_gram22_run32_eq : (box30343_3_gram22_run0.bind (run row30343Orientation.signs 17 0x5084807360527051508680736052705150414031438553105041403165a8319782b5)) = box30343_3_gram22_run32 := by decide +kernel

private theorem box30343_3_gram22_run : box30343_3_gram21_left.bind (run row30343Orientation.signs 49 0x5084807360527051508680736052705150414031438553105041403165a8319782b521b5b2954385a5b495b485b491b4b1545471531075b4547150414031319775b491b4b154547175b4547175b4547175b4547175b49571547153b775b4b1745471) = box30343_3_gram22_run32 :=
  run_from_eq row30343Orientation.signs 32 17 0x5084807360527051508680736052705150414031438553105041403165a8319782b521b5b2954385a5b495b485b491b4b1545471531075b4547150414031319775b491b4b154547175b4547175b4547175b4547175b49571547153b775b4b1745471 box30343_3_gram22_run0_eq (box30343_3_gram22_run32_eq)

private def box30343_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram22_run32 0 0 4 7 (-43414078744161) false).map Grid.toRows)
private def box30343_3_gram22_left : Option (Grid 12) := box30343_3_gram22_leftRows.map Grid.ofRows
private theorem box30343_3_gram22_left_eq : splitChild? row30343Orientation.signs box30343_3_gram22_run32 0 0 4 7 (-43414078744161) false = box30343_3_gram22_left := by decide +kernel

private def box30343_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram22_run32 0 0 4 7 (-43414078744161) true).map Grid.toRows)
private def box30343_3_gram22_right : Option (Grid 12) := box30343_3_gram22_rightRows.map Grid.ofRows
private theorem box30343_3_gram22_right_eq : splitChild? row30343Orientation.signs box30343_3_gram22_run32 0 0 4 7 (-43414078744161) true = box30343_3_gram22_right := by decide +kernel

private def box30343_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram22_left.bind (run row30343Orientation.signs 5 0x85628652658082303210))).map Grid.toRows)
private def box30343_3_gram23_run0 : Option (Grid 12) := box30343_3_gram23_run0Rows.map Grid.ofRows
private theorem box30343_3_gram23_run0_eq : (box30343_3_gram22_left.bind (run row30343Orientation.signs 5 0x85628652658082303210)) = box30343_3_gram23_run0 := by decide +kernel

private theorem box30343_3_gram23_run : box30343_3_gram22_left.bind (run row30343Orientation.signs 5 0x85628652658082303210) = box30343_3_gram23_run0 :=
  box30343_3_gram23_run0_eq

def box30343_3_gram23 : Tree 12 := .close 5 0x85628652658082303210
private theorem box30343_3_gram23_checked : box30343_3_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram23_run (by decide +kernel)

private def box30343_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram22_right.bind (run row30343Orientation.signs 5 0x85628652658082303210))).map Grid.toRows)
private def box30343_3_gram24_run0 : Option (Grid 12) := box30343_3_gram24_run0Rows.map Grid.ofRows
private theorem box30343_3_gram24_run0_eq : (box30343_3_gram22_right.bind (run row30343Orientation.signs 5 0x85628652658082303210)) = box30343_3_gram24_run0 := by decide +kernel

private theorem box30343_3_gram24_run : box30343_3_gram22_right.bind (run row30343Orientation.signs 5 0x85628652658082303210) = box30343_3_gram24_run0 :=
  box30343_3_gram24_run0_eq

def box30343_3_gram24 : Tree 12 := .close 5 0x85628652658082303210
private theorem box30343_3_gram24_checked : box30343_3_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram24_run (by decide +kernel)

def box30343_3_gram22 : Tree 12 := .split 49 0x5084807360527051508680736052705150414031438553105041403165a8319782b521b5b2954385a5b495b485b491b4b1545471531075b4547150414031319775b491b4b154547175b4547175b4547175b4547175b49571547153b775b4b1745471 4 7 (-43414078744161) box30343_3_gram23 box30343_3_gram24
private theorem box30343_3_gram22_checked : box30343_3_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram22_run box30343_3_gram22_left_eq box30343_3_gram22_right_eq box30343_3_gram23_checked box30343_3_gram24_checked

private theorem box30343_3_gram25_run : box30343_3_gram21_right.bind (run row30343Orientation.signs 0 0x0) = box30343_3_gram21_right :=
  run_from_zero row30343Orientation.signs 0 box30343_3_gram21_right

private def box30343_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram21_right 0 0 4 7 (-43414078744161) false).map Grid.toRows)
private def box30343_3_gram25_left : Option (Grid 12) := box30343_3_gram25_leftRows.map Grid.ofRows
private theorem box30343_3_gram25_left_eq : splitChild? row30343Orientation.signs box30343_3_gram21_right 0 0 4 7 (-43414078744161) false = box30343_3_gram25_left := by decide +kernel

private def box30343_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram21_right 0 0 4 7 (-43414078744161) true).map Grid.toRows)
private def box30343_3_gram25_right : Option (Grid 12) := box30343_3_gram25_rightRows.map Grid.ofRows
private theorem box30343_3_gram25_right_eq : splitChild? row30343Orientation.signs box30343_3_gram21_right 0 0 4 7 (-43414078744161) true = box30343_3_gram25_right := by decide +kernel

private def box30343_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram25_left.bind (run row30343Orientation.signs 31 0x703272a1a291729132917251923193212130321021a9319792a6a296a9b491847083a9719271725121303210319797b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_3_gram26_run0 : Option (Grid 12) := box30343_3_gram26_run0Rows.map Grid.ofRows
private theorem box30343_3_gram26_run0_eq : (box30343_3_gram25_left.bind (run row30343Orientation.signs 31 0x703272a1a291729132917251923193212130321021a9319792a6a296a9b491847083a9719271725121303210319797b475b491b481b481a4ba74b174a174)) = box30343_3_gram26_run0 := by decide +kernel

private theorem box30343_3_gram26_run : box30343_3_gram25_left.bind (run row30343Orientation.signs 31 0x703272a1a291729132917251923193212130321021a9319792a6a296a9b491847083a9719271725121303210319797b475b491b481b481a4ba74b174a174) = box30343_3_gram26_run0 :=
  box30343_3_gram26_run0_eq

def box30343_3_gram26 : Tree 12 := .close 31 0x703272a1a291729132917251923193212130321021a9319792a6a296a9b491847083a9719271725121303210319797b475b491b481b481a4ba74b174a174
private theorem box30343_3_gram26_checked : box30343_3_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram26_run (by decide +kernel)

private def box30343_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram25_right.bind (run row30343Orientation.signs 31 0x805440838073875370435471705153104397319775b450b491747083b0435471b051b0415041403193b843b8b3973197b38797b487b475b4b17491745471))).map Grid.toRows)
private def box30343_3_gram27_run0 : Option (Grid 12) := box30343_3_gram27_run0Rows.map Grid.ofRows
private theorem box30343_3_gram27_run0_eq : (box30343_3_gram25_right.bind (run row30343Orientation.signs 31 0x805440838073875370435471705153104397319775b450b491747083b0435471b051b0415041403193b843b8b3973197b38797b487b475b4b17491745471)) = box30343_3_gram27_run0 := by decide +kernel

private theorem box30343_3_gram27_run : box30343_3_gram25_right.bind (run row30343Orientation.signs 31 0x805440838073875370435471705153104397319775b450b491747083b0435471b051b0415041403193b843b8b3973197b38797b487b475b4b17491745471) = box30343_3_gram27_run0 :=
  box30343_3_gram27_run0_eq

def box30343_3_gram27 : Tree 12 := .close 31 0x805440838073875370435471705153104397319775b450b491747083b0435471b051b0415041403193b843b8b3973197b38797b487b475b4b17491745471
private theorem box30343_3_gram27_checked : box30343_3_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram27_run (by decide +kernel)

def box30343_3_gram25 : Tree 12 := .split 0 0x0 4 7 (-43414078744161) box30343_3_gram26 box30343_3_gram27
private theorem box30343_3_gram25_checked : box30343_3_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram25_run box30343_3_gram25_left_eq box30343_3_gram25_right_eq box30343_3_gram26_checked box30343_3_gram27_checked

def box30343_3_gram21 : Tree 12 := .split 8 0x75b454b143b8b38787b48794ba74b174 1 7 (-44279350958268) box30343_3_gram22 box30343_3_gram25
private theorem box30343_3_gram21_checked : box30343_3_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram21_run box30343_3_gram21_left_eq box30343_3_gram21_right_eq box30343_3_gram22_checked box30343_3_gram25_checked

def box30343_3_gram17 : Tree 12 := .split 0 0x0 4 7 (-69999892331680) box30343_3_gram18 box30343_3_gram21
private theorem box30343_3_gram17_checked : box30343_3_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30343_3_gram17_run box30343_3_gram17_left_eq box30343_3_gram17_right_eq box30343_3_gram18_checked box30343_3_gram21_checked

private def box30343_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram16_right.bind (run row30343Orientation.signs 28 0x50212130321075b49084719374b154b1408180312130321031979184b17474b181b4b17474b12130321081b9b17474b1213032103197b174))).map Grid.toRows)
private def box30343_3_gram28_run0 : Option (Grid 12) := box30343_3_gram28_run0Rows.map Grid.ofRows
private theorem box30343_3_gram28_run0_eq : (box30343_3_gram16_right.bind (run row30343Orientation.signs 28 0x50212130321075b49084719374b154b1408180312130321031979184b17474b181b4b17474b12130321081b9b17474b1213032103197b174)) = box30343_3_gram28_run0 := by decide +kernel

private theorem box30343_3_gram28_run : box30343_3_gram16_right.bind (run row30343Orientation.signs 28 0x50212130321075b49084719374b154b1408180312130321031979184b17474b181b4b17474b12130321081b9b17474b1213032103197b174) = box30343_3_gram28_run0 :=
  box30343_3_gram28_run0_eq

private def box30343_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram28_run0 0 0 4 7 (-50647805597032) false).map Grid.toRows)
private def box30343_3_gram28_left : Option (Grid 12) := box30343_3_gram28_leftRows.map Grid.ofRows
private theorem box30343_3_gram28_left_eq : splitChild? row30343Orientation.signs box30343_3_gram28_run0 0 0 4 7 (-50647805597032) false = box30343_3_gram28_left := by decide +kernel

private def box30343_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram28_run0 0 0 4 7 (-50647805597032) true).map Grid.toRows)
private def box30343_3_gram28_right : Option (Grid 12) := box30343_3_gram28_rightRows.map Grid.ofRows
private theorem box30343_3_gram28_right_eq : splitChild? row30343Orientation.signs box30343_3_gram28_run0 0 0 4 7 (-50647805597032) true = box30343_3_gram28_right := by decide +kernel

private def box30343_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram28_left.bind (run row30343Orientation.signs 32 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b043605274b1a0b140b1b091a97192717251b051a0419031803164b893b843b8b6a865a8b3973197b387a8b497b487b4a5b475b491b481b471b48794ba74b174a1745471))).map Grid.toRows)
private def box30343_3_gram29_run0 : Option (Grid 12) := box30343_3_gram29_run0Rows.map Grid.ofRows
private theorem box30343_3_gram29_run0_eq : (box30343_3_gram28_left.bind (run row30343Orientation.signs 32 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b043605274b1a0b140b1b091a97192717251b051a0419031803164b893b843b8b6a865a8b3973197b387a8b497b487b4a5b475b491b481b471b48794ba74b174a1745471)) = box30343_3_gram29_run0 := by decide +kernel

private def box30343_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram29_run0.bind (run row30343Orientation.signs 19 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b0436052))).map Grid.toRows)
private def box30343_3_gram29_run32 : Option (Grid 12) := box30343_3_gram29_run32Rows.map Grid.ofRows
private theorem box30343_3_gram29_run32_eq : (box30343_3_gram29_run0.bind (run row30343Orientation.signs 19 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b0436052)) = box30343_3_gram29_run32 := by decide +kernel

private theorem box30343_3_gram29_run : box30343_3_gram28_left.bind (run row30343Orientation.signs 51 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b043605274b1a0b140b1b091a97192717251b051a0419031803164b893b843b8b6a865a8b3973197b387a8b497b487b4a5b475b491b481b471b48794ba74b174a1745471) = box30343_3_gram29_run32 :=
  run_from_eq row30343Orientation.signs 32 19 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b043605274b1a0b140b1b091a97192717251b051a0419031803164b893b843b8b6a865a8b3973197b387a8b497b487b4a5b475b491b481b471b48794ba74b174a1745471 box30343_3_gram29_run0_eq (box30343_3_gram29_run32_eq)

def box30343_3_gram29 : Tree 12 := .close 51 0x421042ba21ba40ba40b9b09842a690a680a6a296a086a0b4a894ba74a974b174a174b043605274b1a0b140b1b091a97192717251b051a0419031803164b893b843b8b6a865a8b3973197b387a8b497b487b4a5b475b491b481b471b48794ba74b174a1745471
private theorem box30343_3_gram29_checked : box30343_3_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram29_run (by decide +kernel)

private def box30343_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram28_right.bind (run row30343Orientation.signs 19 0x75b491847193708354b1b091a041903193b843b8b397b38797b487b4a1b481b48794ba74b174))).map Grid.toRows)
private def box30343_3_gram30_run0 : Option (Grid 12) := box30343_3_gram30_run0Rows.map Grid.ofRows
private theorem box30343_3_gram30_run0_eq : (box30343_3_gram28_right.bind (run row30343Orientation.signs 19 0x75b491847193708354b1b091a041903193b843b8b397b38797b487b4a1b481b48794ba74b174)) = box30343_3_gram30_run0 := by decide +kernel

private theorem box30343_3_gram30_run : box30343_3_gram28_right.bind (run row30343Orientation.signs 19 0x75b491847193708354b1b091a041903193b843b8b397b38797b487b4a1b481b48794ba74b174) = box30343_3_gram30_run0 :=
  box30343_3_gram30_run0_eq

private def box30343_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram30_run0 0 0 1 7 (11006147789588) false).map Grid.toRows)
private def box30343_3_gram30_left : Option (Grid 12) := box30343_3_gram30_leftRows.map Grid.ofRows
private theorem box30343_3_gram30_left_eq : splitChild? row30343Orientation.signs box30343_3_gram30_run0 0 0 1 7 (11006147789588) false = box30343_3_gram30_left := by decide +kernel

private def box30343_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram30_run0 0 0 1 7 (11006147789588) true).map Grid.toRows)
private def box30343_3_gram30_right : Option (Grid 12) := box30343_3_gram30_rightRows.map Grid.ofRows
private theorem box30343_3_gram30_right_eq : splitChild? row30343Orientation.signs box30343_3_gram30_run0 0 0 1 7 (11006147789588) true = box30343_3_gram30_right := by decide +kernel

private def box30343_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram30_left.bind (run row30343Orientation.signs 25 0x109770939062605260a8a0b450b4b0848073a0b1b051705175b450b45074b0435471927140717251b05175b4b174a1745471))).map Grid.toRows)
private def box30343_3_gram31_run0 : Option (Grid 12) := box30343_3_gram31_run0Rows.map Grid.ofRows
private theorem box30343_3_gram31_run0_eq : (box30343_3_gram30_left.bind (run row30343Orientation.signs 25 0x109770939062605260a8a0b450b4b0848073a0b1b051705175b450b45074b0435471927140717251b05175b4b174a1745471)) = box30343_3_gram31_run0 := by decide +kernel

private theorem box30343_3_gram31_run : box30343_3_gram30_left.bind (run row30343Orientation.signs 25 0x109770939062605260a8a0b450b4b0848073a0b1b051705175b450b45074b0435471927140717251b05175b4b174a1745471) = box30343_3_gram31_run0 :=
  box30343_3_gram31_run0_eq

def box30343_3_gram31 : Tree 12 := .close 25 0x109770939062605260a8a0b450b4b0848073a0b1b051705175b450b45074b0435471927140717251b05175b4b174a1745471
private theorem box30343_3_gram31_checked : box30343_3_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box30343_3_gram31_run (by decide +kernel)

private def box30343_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram30_right.bind (run row30343Orientation.signs 32 0x971070939062605297b19271725193b860a872b575b4a0b460b450b49184b0845074719354b1a0b1ba7154714071b251b05170418031b6a8b397319775b4a1b481b4b174a1749174b04397b1ba7154714071))).map Grid.toRows)
private def box30343_3_gram32_run0 : Option (Grid 12) := box30343_3_gram32_run0Rows.map Grid.ofRows
private theorem box30343_3_gram32_run0_eq : (box30343_3_gram30_right.bind (run row30343Orientation.signs 32 0x971070939062605297b19271725193b860a872b575b4a0b460b450b49184b0845074719354b1a0b1ba7154714071b251b05170418031b6a8b397319775b4a1b481b4b174a1749174b04397b1ba7154714071)) = box30343_3_gram32_run0 := by decide +kernel

private def box30343_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_gram32_run0.bind (run row30343Orientation.signs 9 0x971070939062605297b19271725193b860a8))).map Grid.toRows)
private def box30343_3_gram32_run32 : Option (Grid 12) := box30343_3_gram32_run32Rows.map Grid.ofRows
private theorem box30343_3_gram32_run32_eq : (box30343_3_gram32_run0.bind (run row30343Orientation.signs 9 0x971070939062605297b19271725193b860a8)) = box30343_3_gram32_run32 := by decide +kernel

private theorem box30343_3_gram32_run : box30343_3_gram30_right.bind (run row30343Orientation.signs 41 0x971070939062605297b19271725193b860a872b575b4a0b460b450b49184b0845074719354b1a0b1ba7154714071b251b05170418031b6a8b397319775b4a1b481b4b174a1749174b04397b1ba7154714071) = box30343_3_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 9 0x971070939062605297b19271725193b860a872b575b4a0b460b450b49184b0845074719354b1a0b1ba7154714071b251b05170418031b6a8b397319775b4a1b481b4b174a1749174b04397b1ba7154714071 box30343_3_gram32_run0_eq (box30343_3_gram32_run32_eq)

def box30343_3_gram32 : Tree 12 := .close 41 0x971070939062605297b19271725193b860a872b575b4a0b460b450b49184b0845074719354b1a0b1ba7154714071b251b05170418031b6a8b397319775b4a1b481b4b174a1749174b04397b1ba7154714071
private theorem box30343_3_gram32_checked : box30343_3_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_3_gram32_run (by decide +kernel)

def box30343_3_gram30 : Tree 12 := .split 19 0x75b491847193708354b1b091a041903193b843b8b397b38797b487b4a1b481b48794ba74b174 1 7 (11006147789588) box30343_3_gram31 box30343_3_gram32
private theorem box30343_3_gram30_checked : box30343_3_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram30_run box30343_3_gram30_left_eq box30343_3_gram30_right_eq box30343_3_gram31_checked box30343_3_gram32_checked

def box30343_3_gram28 : Tree 12 := .split 28 0x50212130321075b49084719374b154b1408180312130321031979184b17474b181b4b17474b12130321081b9b17474b1213032103197b174 4 7 (-50647805597032) box30343_3_gram29 box30343_3_gram30
private theorem box30343_3_gram28_checked : box30343_3_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram28_run box30343_3_gram28_left_eq box30343_3_gram28_right_eq box30343_3_gram29_checked box30343_3_gram30_checked

def box30343_3_gram16 : Tree 12 := .split 0 0x0 1 7 (-13988921254741) box30343_3_gram17 box30343_3_gram28
theorem box30343_3_gram16_checked : box30343_3_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_3_gram16_run box30343_3_gram16_left_eq box30343_3_gram16_right_eq box30343_3_gram17_checked box30343_3_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
