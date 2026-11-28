module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds

/-! # Gram checks for row 23817 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram11_left.bind (run row23817Orientation.signs 3 0x605250212160))).map Grid.toRows)
private def box23817_10_gram12_run0 : Option (Grid 12) := box23817_10_gram12_run0Rows.map Grid.ofRows
private theorem box23817_10_gram12_run0_eq : (box23817_10_gram11_left.bind (run row23817Orientation.signs 3 0x605250212160)) = box23817_10_gram12_run0 := by decide +kernel

private theorem box23817_10_gram12_run : box23817_10_gram11_left.bind (run row23817Orientation.signs 3 0x605250212160) = box23817_10_gram12_run0 :=
  box23817_10_gram12_run0_eq

private def box23817_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram12_run0 0 0 0 7 (152822231452243) false).map Grid.toRows)
private def box23817_10_gram12_left : Option (Grid 12) := box23817_10_gram12_leftRows.map Grid.ofRows
private theorem box23817_10_gram12_left_eq : splitChild? row23817Orientation.signs box23817_10_gram12_run0 0 0 0 7 (152822231452243) false = box23817_10_gram12_left := by decide +kernel

private def box23817_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram12_run0 0 0 0 7 (152822231452243) true).map Grid.toRows)
private def box23817_10_gram12_right : Option (Grid 12) := box23817_10_gram12_rightRows.map Grid.ofRows
private theorem box23817_10_gram12_right_eq : splitChild? row23817Orientation.signs box23817_10_gram12_run0 0 0 0 7 (152822231452243) true = box23817_10_gram12_right := by decide +kernel

private theorem box23817_10_gram13_run : box23817_10_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_10_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_10_gram12_left

private def box23817_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram12_left 0 0 1 2 (72228467835444) false).map Grid.toRows)
private def box23817_10_gram13_left : Option (Grid 12) := box23817_10_gram13_leftRows.map Grid.ofRows
private theorem box23817_10_gram13_left_eq : splitChild? row23817Orientation.signs box23817_10_gram12_left 0 0 1 2 (72228467835444) false = box23817_10_gram13_left := by decide +kernel

private def box23817_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram12_left 0 0 1 2 (72228467835444) true).map Grid.toRows)
private def box23817_10_gram13_right : Option (Grid 12) := box23817_10_gram13_rightRows.map Grid.ofRows
private theorem box23817_10_gram13_right_eq : splitChild? row23817Orientation.signs box23817_10_gram12_left 0 0 1 2 (72228467835444) true = box23817_10_gram13_right := by decide +kernel

private def box23817_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram13_left.bind (run row23817Orientation.signs 32 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021a6907160a0729162a641a241923190317621a17691624261a6419231716021607620a17691639153635260523251a64176215321502191602160712061204210))).map Grid.toRows)
private def box23817_10_gram14_run0 : Option (Grid 12) := box23817_10_gram14_run0Rows.map Grid.ofRows
private theorem box23817_10_gram14_run0_eq : (box23817_10_gram13_left.bind (run row23817Orientation.signs 32 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021a6907160a0729162a641a241923190317621a17691624261a6419231716021607620a17691639153635260523251a64176215321502191602160712061204210)) = box23817_10_gram14_run0 := by decide +kernel

private def box23817_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram14_run0.bind (run row23817Orientation.signs 26 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021))).map Grid.toRows)
private def box23817_10_gram14_run32 : Option (Grid 12) := box23817_10_gram14_run32Rows.map Grid.ofRows
private theorem box23817_10_gram14_run32_eq : (box23817_10_gram14_run0.bind (run row23817Orientation.signs 26 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021)) = box23817_10_gram14_run32 := by decide +kernel

private theorem box23817_10_gram14_run : box23817_10_gram13_left.bind (run row23817Orientation.signs 58 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021a6907160a0729162a641a241923190317621a17691624261a6419231716021607620a17691639153635260523251a64176215321502191602160712061204210) = box23817_10_gram14_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021a6907160a0729162a641a241923190317621a17691624261a6419231716021607620a17691639153635260523251a64176215321502191602160712061204210 box23817_10_gram14_run0_eq (box23817_10_gram14_run32_eq)

def box23817_10_gram14 : Tree 12 := .close 58 0x706276a1a690a16071607620a0769043a6714361a06194a064a0a69071606310a176a0766052a671a06190317621642143215021a6907160a0729162a641a241923190317621a17691624261a6419231716021607620a17691639153635260523251a64176215321502191602160712061204210
private theorem box23817_10_gram14_checked : box23817_10_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram14_run (by decide +kernel)

private def box23817_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram13_right.bind (run row23817Orientation.signs 11 0xa176a641762192536152605271325321502171203210))).map Grid.toRows)
private def box23817_10_gram15_run0 : Option (Grid 12) := box23817_10_gram15_run0Rows.map Grid.ofRows
private theorem box23817_10_gram15_run0_eq : (box23817_10_gram13_right.bind (run row23817Orientation.signs 11 0xa176a641762192536152605271325321502171203210)) = box23817_10_gram15_run0 := by decide +kernel

private theorem box23817_10_gram15_run : box23817_10_gram13_right.bind (run row23817Orientation.signs 11 0xa176a641762192536152605271325321502171203210) = box23817_10_gram15_run0 :=
  box23817_10_gram15_run0_eq

private def box23817_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram15_run0 0 0 0 7 (143650657008488) false).map Grid.toRows)
private def box23817_10_gram15_left : Option (Grid 12) := box23817_10_gram15_leftRows.map Grid.ofRows
private theorem box23817_10_gram15_left_eq : splitChild? row23817Orientation.signs box23817_10_gram15_run0 0 0 0 7 (143650657008488) false = box23817_10_gram15_left := by decide +kernel

private def box23817_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram15_run0 0 0 0 7 (143650657008488) true).map Grid.toRows)
private def box23817_10_gram15_right : Option (Grid 12) := box23817_10_gram15_rightRows.map Grid.ofRows
private theorem box23817_10_gram15_right_eq : splitChild? row23817Orientation.signs box23817_10_gram15_run0 0 0 0 7 (143650657008488) true = box23817_10_gram15_right := by decide +kernel

private def box23817_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram15_left.bind (run row23817Orientation.signs 16 0xa2969162923191629231916292319162a6719231a1769162a641762176207120))).map Grid.toRows)
private def box23817_10_gram16_run0 : Option (Grid 12) := box23817_10_gram16_run0Rows.map Grid.ofRows
private theorem box23817_10_gram16_run0_eq : (box23817_10_gram15_left.bind (run row23817Orientation.signs 16 0xa2969162923191629231916292319162a6719231a1769162a641762176207120)) = box23817_10_gram16_run0 := by decide +kernel

private theorem box23817_10_gram16_run : box23817_10_gram15_left.bind (run row23817Orientation.signs 16 0xa2969162923191629231916292319162a6719231a1769162a641762176207120) = box23817_10_gram16_run0 :=
  box23817_10_gram16_run0_eq

private def box23817_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram16_run0 0 0 1 2 (78802325494242) false).map Grid.toRows)
private def box23817_10_gram16_left : Option (Grid 12) := box23817_10_gram16_leftRows.map Grid.ofRows
private theorem box23817_10_gram16_left_eq : splitChild? row23817Orientation.signs box23817_10_gram16_run0 0 0 1 2 (78802325494242) false = box23817_10_gram16_left := by decide +kernel

private def box23817_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram16_run0 0 0 1 2 (78802325494242) true).map Grid.toRows)
private def box23817_10_gram16_right : Option (Grid 12) := box23817_10_gram16_rightRows.map Grid.ofRows
private theorem box23817_10_gram16_right_eq : splitChild? row23817Orientation.signs box23817_10_gram16_run0 0 0 1 2 (78802325494242) true = box23817_10_gram16_right := by decide +kernel

private def box23817_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram16_left.bind (run row23817Orientation.signs 28 0x30a773a6a396a096a076a693a372a671903176217620a396a296a693a37291626352615260527132a6719231762173216321502171203210))).map Grid.toRows)
private def box23817_10_gram17_run0 : Option (Grid 12) := box23817_10_gram17_run0Rows.map Grid.ofRows
private theorem box23817_10_gram17_run0_eq : (box23817_10_gram16_left.bind (run row23817Orientation.signs 28 0x30a773a6a396a096a076a693a372a671903176217620a396a296a693a37291626352615260527132a6719231762173216321502171203210)) = box23817_10_gram17_run0 := by decide +kernel

private theorem box23817_10_gram17_run : box23817_10_gram16_left.bind (run row23817Orientation.signs 28 0x30a773a6a396a096a076a693a372a671903176217620a396a296a693a37291626352615260527132a6719231762173216321502171203210) = box23817_10_gram17_run0 :=
  box23817_10_gram17_run0_eq

def box23817_10_gram17 : Tree 12 := .close 28 0x30a773a6a396a096a076a693a372a671903176217620a396a296a693a37291626352615260527132a6719231762173216321502171203210
private theorem box23817_10_gram17_checked : box23817_10_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram17_run (by decide +kernel)

private def box23817_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram16_right.bind (run row23817Orientation.signs 21 0xa693a372a67176a9a396a296a6939753a37263526152763275327132a671923176217321632171203210))).map Grid.toRows)
private def box23817_10_gram18_run0 : Option (Grid 12) := box23817_10_gram18_run0Rows.map Grid.ofRows
private theorem box23817_10_gram18_run0_eq : (box23817_10_gram16_right.bind (run row23817Orientation.signs 21 0xa693a372a67176a9a396a296a6939753a37263526152763275327132a671923176217321632171203210)) = box23817_10_gram18_run0 := by decide +kernel

private theorem box23817_10_gram18_run : box23817_10_gram16_right.bind (run row23817Orientation.signs 21 0xa693a372a67176a9a396a296a6939753a37263526152763275327132a671923176217321632171203210) = box23817_10_gram18_run0 :=
  box23817_10_gram18_run0_eq

def box23817_10_gram18 : Tree 12 := .close 21 0xa693a372a67176a9a396a296a6939753a37263526152763275327132a671923176217321632171203210
private theorem box23817_10_gram18_checked : box23817_10_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram18_run (by decide +kernel)

def box23817_10_gram16 : Tree 12 := .split 16 0xa2969162923191629231916292319162a6719231a1769162a641762176207120 1 2 (78802325494242) box23817_10_gram17 box23817_10_gram18
private theorem box23817_10_gram16_checked : box23817_10_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram16_run box23817_10_gram16_left_eq box23817_10_gram16_right_eq box23817_10_gram17_checked box23817_10_gram18_checked

private def box23817_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram15_right.bind (run row23817Orientation.signs 7 0x9162923191629231916292319162))).map Grid.toRows)
private def box23817_10_gram19_run0 : Option (Grid 12) := box23817_10_gram19_run0Rows.map Grid.ofRows
private theorem box23817_10_gram19_run0_eq : (box23817_10_gram15_right.bind (run row23817Orientation.signs 7 0x9162923191629231916292319162)) = box23817_10_gram19_run0 := by decide +kernel

private theorem box23817_10_gram19_run : box23817_10_gram15_right.bind (run row23817Orientation.signs 7 0x9162923191629231916292319162) = box23817_10_gram19_run0 :=
  box23817_10_gram19_run0_eq

private def box23817_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram19_run0 0 0 1 2 (78802325494242) false).map Grid.toRows)
private def box23817_10_gram19_left : Option (Grid 12) := box23817_10_gram19_leftRows.map Grid.ofRows
private theorem box23817_10_gram19_left_eq : splitChild? row23817Orientation.signs box23817_10_gram19_run0 0 0 1 2 (78802325494242) false = box23817_10_gram19_left := by decide +kernel

private def box23817_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram19_run0 0 0 1 2 (78802325494242) true).map Grid.toRows)
private def box23817_10_gram19_right : Option (Grid 12) := box23817_10_gram19_rightRows.map Grid.ofRows
private theorem box23817_10_gram19_right_eq : splitChild? row23817Orientation.signs box23817_10_gram19_run0 0 0 1 2 (78802325494242) true = box23817_10_gram19_right := by decide +kernel

private def box23817_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram19_left.bind (run row23817Orientation.signs 32 0xa690a670a0969043432194a0a07690434261a061406194a064a0a690a096a176a07690314321a690a076a0729162a6714261a641923190317621a296a176916261526052a671425192317621502171203210))).map Grid.toRows)
private def box23817_10_gram20_run0 : Option (Grid 12) := box23817_10_gram20_run0Rows.map Grid.ofRows
private theorem box23817_10_gram20_run0_eq : (box23817_10_gram19_left.bind (run row23817Orientation.signs 32 0xa690a670a0969043432194a0a07690434261a061406194a064a0a690a096a176a07690314321a690a076a0729162a6714261a641923190317621a296a176916261526052a671425192317621502171203210)) = box23817_10_gram20_run0 := by decide +kernel

private def box23817_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram20_run0.bind (run row23817Orientation.signs 9 0xa690a670a0969043432194a0a07690434261))).map Grid.toRows)
private def box23817_10_gram20_run32 : Option (Grid 12) := box23817_10_gram20_run32Rows.map Grid.ofRows
private theorem box23817_10_gram20_run32_eq : (box23817_10_gram20_run0.bind (run row23817Orientation.signs 9 0xa690a670a0969043432194a0a07690434261)) = box23817_10_gram20_run32 := by decide +kernel

private theorem box23817_10_gram20_run : box23817_10_gram19_left.bind (run row23817Orientation.signs 41 0xa690a670a0969043432194a0a07690434261a061406194a064a0a690a096a176a07690314321a690a076a0729162a6714261a641923190317621a296a176916261526052a671425192317621502171203210) = box23817_10_gram20_run32 :=
  run_from_eq row23817Orientation.signs 32 9 0xa690a670a0969043432194a0a07690434261a061406194a064a0a690a096a176a07690314321a690a076a0729162a6714261a641923190317621a296a176916261526052a671425192317621502171203210 box23817_10_gram20_run0_eq (box23817_10_gram20_run32_eq)

def box23817_10_gram20 : Tree 12 := .close 41 0xa690a670a0969043432194a0a07690434261a061406194a064a0a690a096a176a07690314321a690a076a0729162a6714261a641923190317621a296a176916261526052a671425192317621502171203210
private theorem box23817_10_gram20_checked : box23817_10_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram20_run (by decide +kernel)

private def box23817_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram19_right.bind (run row23817Orientation.signs 32 0xa096a0769043607276a194a043a0a690a396a096a176a076a693a37290314321a396a296a693a3729162a671426192317621a2969162635261526052a67142519231762173215321502171203210))).map Grid.toRows)
private def box23817_10_gram21_run0 : Option (Grid 12) := box23817_10_gram21_run0Rows.map Grid.ofRows
private theorem box23817_10_gram21_run0_eq : (box23817_10_gram19_right.bind (run row23817Orientation.signs 32 0xa096a0769043607276a194a043a0a690a396a096a176a076a693a37290314321a396a296a693a3729162a671426192317621a2969162635261526052a67142519231762173215321502171203210)) = box23817_10_gram21_run0 := by decide +kernel

private def box23817_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram21_run0.bind (run row23817Orientation.signs 7 0xa096a0769043607276a194a043a0))).map Grid.toRows)
private def box23817_10_gram21_run32 : Option (Grid 12) := box23817_10_gram21_run32Rows.map Grid.ofRows
private theorem box23817_10_gram21_run32_eq : (box23817_10_gram21_run0.bind (run row23817Orientation.signs 7 0xa096a0769043607276a194a043a0)) = box23817_10_gram21_run32 := by decide +kernel

private theorem box23817_10_gram21_run : box23817_10_gram19_right.bind (run row23817Orientation.signs 39 0xa096a0769043607276a194a043a0a690a396a096a176a076a693a37290314321a396a296a693a3729162a671426192317621a2969162635261526052a67142519231762173215321502171203210) = box23817_10_gram21_run32 :=
  run_from_eq row23817Orientation.signs 32 7 0xa096a0769043607276a194a043a0a690a396a096a176a076a693a37290314321a396a296a693a3729162a671426192317621a2969162635261526052a67142519231762173215321502171203210 box23817_10_gram21_run0_eq (box23817_10_gram21_run32_eq)

def box23817_10_gram21 : Tree 12 := .close 39 0xa096a0769043607276a194a043a0a690a396a096a176a076a693a37290314321a396a296a693a3729162a671426192317621a2969162635261526052a67142519231762173215321502171203210
private theorem box23817_10_gram21_checked : box23817_10_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram21_run (by decide +kernel)

def box23817_10_gram19 : Tree 12 := .split 7 0x9162923191629231916292319162 1 2 (78802325494242) box23817_10_gram20 box23817_10_gram21
private theorem box23817_10_gram19_checked : box23817_10_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram19_run box23817_10_gram19_left_eq box23817_10_gram19_right_eq box23817_10_gram20_checked box23817_10_gram21_checked

def box23817_10_gram15 : Tree 12 := .split 11 0xa176a641762192536152605271325321502171203210 0 7 (143650657008488) box23817_10_gram16 box23817_10_gram19
private theorem box23817_10_gram15_checked : box23817_10_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram15_run box23817_10_gram15_left_eq box23817_10_gram15_right_eq box23817_10_gram16_checked box23817_10_gram19_checked

def box23817_10_gram13 : Tree 12 := .split 0 0x0 1 2 (72228467835444) box23817_10_gram14 box23817_10_gram15
private theorem box23817_10_gram13_checked : box23817_10_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram13_run box23817_10_gram13_left_eq box23817_10_gram13_right_eq box23817_10_gram14_checked box23817_10_gram15_checked

private theorem box23817_10_gram22_run : box23817_10_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_10_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_10_gram12_right

private def box23817_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram12_right 0 0 1 2 (72228467835444) false).map Grid.toRows)
private def box23817_10_gram22_left : Option (Grid 12) := box23817_10_gram22_leftRows.map Grid.ofRows
private theorem box23817_10_gram22_left_eq : splitChild? row23817Orientation.signs box23817_10_gram12_right 0 0 1 2 (72228467835444) false = box23817_10_gram22_left := by decide +kernel

private def box23817_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram12_right 0 0 1 2 (72228467835444) true).map Grid.toRows)
private def box23817_10_gram22_right : Option (Grid 12) := box23817_10_gram22_rightRows.map Grid.ofRows
private theorem box23817_10_gram22_right_eq : splitChild? row23817Orientation.signs box23817_10_gram12_right 0 0 1 2 (72228467835444) true = box23817_10_gram22_right := by decide +kernel

private def box23817_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram22_left.bind (run row23817Orientation.signs 32 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641923176215021716021607620a276a17691626052a641923176215021716021607620a17691639153635260523251a64176215321502191602160712061204210))).map Grid.toRows)
private def box23817_10_gram23_run0 : Option (Grid 12) := box23817_10_gram23_run0Rows.map Grid.ofRows
private theorem box23817_10_gram23_run0_eq : (box23817_10_gram22_left.bind (run row23817Orientation.signs 32 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641923176215021716021607620a276a17691626052a641923176215021716021607620a17691639153635260523251a64176215321502191602160712061204210)) = box23817_10_gram23_run0 := by decide +kernel

private def box23817_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram23_run0.bind (run row23817Orientation.signs 32 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641))).map Grid.toRows)
private def box23817_10_gram23_run32 : Option (Grid 12) := box23817_10_gram23_run32Rows.map Grid.ofRows
private theorem box23817_10_gram23_run32_eq : (box23817_10_gram23_run0.bind (run row23817Orientation.signs 32 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641)) = box23817_10_gram23_run32 := by decide +kernel

private def box23817_10_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram23_run32.bind (run row23817Orientation.signs 32 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a07682714261))).map Grid.toRows)
private def box23817_10_gram23_run64 : Option (Grid 12) := box23817_10_gram23_run64Rows.map Grid.ofRows
private theorem box23817_10_gram23_run64_eq : (box23817_10_gram23_run32.bind (run row23817Orientation.signs 32 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a07682714261)) = box23817_10_gram23_run64 := by decide +kernel

private def box23817_10_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram23_run64.bind (run row23817Orientation.signs 26 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a076649394539043))).map Grid.toRows)
private def box23817_10_gram23_run96 : Option (Grid 12) := box23817_10_gram23_run96Rows.map Grid.ofRows
private theorem box23817_10_gram23_run96_eq : (box23817_10_gram23_run64.bind (run row23817Orientation.signs 26 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a076649394539043)) = box23817_10_gram23_run96 := by decide +kernel

private theorem box23817_10_gram23_run : box23817_10_gram22_left.bind (run row23817Orientation.signs 122 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641923176215021716021607620a276a17691626052a641923176215021716021607620a17691639153635260523251a64176215321502191602160712061204210) = box23817_10_gram23_run96 :=
  run_from_eq row23817Orientation.signs 32 90 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641923176215021716021607620a276a17691626052a641923176215021716021607620a17691639153635260523251a64176215321502191602160712061204210 box23817_10_gram23_run0_eq (run_from_eq row23817Orientation.signs 32 58 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641 box23817_10_gram23_run32_eq (run_from_eq row23817Orientation.signs 32 26 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a07682714261 box23817_10_gram23_run64_eq (box23817_10_gram23_run96_eq)))

def box23817_10_gram23 : Tree 12 := .close 122 0x906494b364b36493b9639453b943904343b2b382b942b34282b1b26142614061432194a064a0a690426081b6a0766493945390439562b142b132867154614261a06140619231432194a064a0a6905310a176a0769043b3829162b3424261a06140616421432194a064a0a690a176a076827142614061923190317621a690a07691626052923190315021a6907160216076206310a076a07291626052a241923190317621502171602160a176916260524261a641923176215021716021607620a276a17691626052a641923176215021716021607620a17691639153635260523251a64176215321502191602160712061204210
private theorem box23817_10_gram23_checked : box23817_10_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram23_run (by decide +kernel)

private def box23817_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram22_right.bind (run row23817Orientation.signs 4 0x5461925361523210))).map Grid.toRows)
private def box23817_10_gram24_run0 : Option (Grid 12) := box23817_10_gram24_run0Rows.map Grid.ofRows
private theorem box23817_10_gram24_run0_eq : (box23817_10_gram22_right.bind (run row23817Orientation.signs 4 0x5461925361523210)) = box23817_10_gram24_run0 := by decide +kernel

private theorem box23817_10_gram24_run : box23817_10_gram22_right.bind (run row23817Orientation.signs 4 0x5461925361523210) = box23817_10_gram24_run0 :=
  box23817_10_gram24_run0_eq

private def box23817_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram24_run0 0 0 0 7 (161993805895998) false).map Grid.toRows)
private def box23817_10_gram24_left : Option (Grid 12) := box23817_10_gram24_leftRows.map Grid.ofRows
private theorem box23817_10_gram24_left_eq : splitChild? row23817Orientation.signs box23817_10_gram24_run0 0 0 0 7 (161993805895998) false = box23817_10_gram24_left := by decide +kernel

private def box23817_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram24_run0 0 0 0 7 (161993805895998) true).map Grid.toRows)
private def box23817_10_gram24_right : Option (Grid 12) := box23817_10_gram24_rightRows.map Grid.ofRows
private theorem box23817_10_gram24_right_eq : splitChild? row23817Orientation.signs box23817_10_gram24_run0 0 0 0 7 (161993805895998) true = box23817_10_gram24_right := by decide +kernel

private def box23817_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram24_left.bind (run row23817Orientation.signs 6 0x9162a6419231916292319162))).map Grid.toRows)
private def box23817_10_gram25_run0 : Option (Grid 12) := box23817_10_gram25_run0Rows.map Grid.ofRows
private theorem box23817_10_gram25_run0_eq : (box23817_10_gram24_left.bind (run row23817Orientation.signs 6 0x9162a6419231916292319162)) = box23817_10_gram25_run0 := by decide +kernel

private theorem box23817_10_gram25_run : box23817_10_gram24_left.bind (run row23817Orientation.signs 6 0x9162a6419231916292319162) = box23817_10_gram25_run0 :=
  box23817_10_gram25_run0_eq

private def box23817_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram25_run0 0 0 1 2 (78802325494242) false).map Grid.toRows)
private def box23817_10_gram25_left : Option (Grid 12) := box23817_10_gram25_leftRows.map Grid.ofRows
private theorem box23817_10_gram25_left_eq : splitChild? row23817Orientation.signs box23817_10_gram25_run0 0 0 1 2 (78802325494242) false = box23817_10_gram25_left := by decide +kernel

private def box23817_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram25_run0 0 0 1 2 (78802325494242) true).map Grid.toRows)
private def box23817_10_gram25_right : Option (Grid 12) := box23817_10_gram25_rightRows.map Grid.ofRows
private theorem box23817_10_gram25_right_eq : splitChild? row23817Orientation.signs box23817_10_gram25_run0 0 0 1 2 (78802325494242) true = box23817_10_gram25_right := by decide +kernel

private def box23817_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram25_left.bind (run row23817Orientation.signs 32 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a0764261a0614061903164a0a690a076a690a0729162a641a24192319031a17691624261a64192317621a17691626152605275324251923176217321502171203210))).map Grid.toRows)
private def box23817_10_gram26_run0 : Option (Grid 12) := box23817_10_gram26_run0Rows.map Grid.ofRows
private theorem box23817_10_gram26_run0_eq : (box23817_10_gram25_left.bind (run row23817Orientation.signs 32 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a0764261a0614061903164a0a690a076a690a0729162a641a24192319031a17691624261a64192317621a17691626152605275324251923176217321502171203210)) = box23817_10_gram26_run0 := by decide +kernel

private def box23817_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram26_run0.bind (run row23817Orientation.signs 31 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a076))).map Grid.toRows)
private def box23817_10_gram26_run32 : Option (Grid 12) := box23817_10_gram26_run32Rows.map Grid.ofRows
private theorem box23817_10_gram26_run32_eq : (box23817_10_gram26_run0.bind (run row23817Orientation.signs 31 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a076)) = box23817_10_gram26_run32 := by decide +kernel

private theorem box23817_10_gram26_run : box23817_10_gram25_left.bind (run row23817Orientation.signs 63 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a0764261a0614061903164a0a690a076a690a0729162a641a24192319031a17691624261a64192317621a17691626152605275324251923176217321502171203210) = box23817_10_gram26_run32 :=
  run_from_eq row23817Orientation.signs 32 31 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a0764261a0614061903164a0a690a076a690a0729162a641a24192319031a17691624261a64192317621a17691626152605275324251923176217321502171203210 box23817_10_gram26_run0_eq (box23817_10_gram26_run32_eq)

def box23817_10_gram26 : Tree 12 := .close 63 0x21b8b2969243b942b1428271b26142619231432194a064a0a690b960a076a67590439162b1424261b061a0614061a5419231432194a064a0a690a176a0764261a0614061903164a0a690a076a690a0729162a641a24192319031a17691624261a64192317621a17691626152605275324251923176217321502171203210
private theorem box23817_10_gram26_checked : box23817_10_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram26_run (by decide +kernel)

private def box23817_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram25_right.bind (run row23817Orientation.signs 32 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076a0619031a690a176a076916292319031a690a0769162a0714261a641923176216421a17691626352615260527532425140519231762173215321502171203210))).map Grid.toRows)
private def box23817_10_gram27_run0 : Option (Grid 12) := box23817_10_gram27_run0Rows.map Grid.ofRows
private theorem box23817_10_gram27_run0_eq : (box23817_10_gram25_right.bind (run row23817Orientation.signs 32 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076a0619031a690a176a076916292319031a690a0769162a0714261a641923176216421a17691626352615260527532425140519231762173215321502171203210)) = box23817_10_gram27_run0 := by decide +kernel

private def box23817_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram27_run0.bind (run row23817Orientation.signs 31 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076))).map Grid.toRows)
private def box23817_10_gram27_run32 : Option (Grid 12) := box23817_10_gram27_run32Rows.map Grid.ofRows
private theorem box23817_10_gram27_run32_eq : (box23817_10_gram27_run0.bind (run row23817Orientation.signs 31 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076)) = box23817_10_gram27_run32 := by decide +kernel

private theorem box23817_10_gram27_run : box23817_10_gram25_right.bind (run row23817Orientation.signs 63 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076a0619031a690a176a076916292319031a690a0769162a0714261a641923176216421a17691626352615260527532425140519231762173215321502171203210) = box23817_10_gram27_run32 :=
  run_from_eq row23817Orientation.signs 32 31 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076a0619031a690a176a076916292319031a690a0769162a0714261a641923176216421a17691626352615260527532425140519231762173215321502171203210 box23817_10_gram27_run0_eq (box23817_10_gram27_run32_eq)

def box23817_10_gram27 : Tree 12 := .close 63 0x9064649394539043634240615421432194a064a0a6909576a07697a5a6759043956243614261a0614061a54192315421432194a064a0a690a640a176a076a0619031a690a176a076916292319031a690a0769162a0714261a641923176216421a17691626352615260527532425140519231762173215321502171203210
private theorem box23817_10_gram27_checked : box23817_10_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram27_run (by decide +kernel)

def box23817_10_gram25 : Tree 12 := .split 6 0x9162a6419231916292319162 1 2 (78802325494242) box23817_10_gram26 box23817_10_gram27
private theorem box23817_10_gram25_checked : box23817_10_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram25_run box23817_10_gram25_left_eq box23817_10_gram25_right_eq box23817_10_gram26_checked box23817_10_gram27_checked

private def box23817_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram24_right.bind (run row23817Orientation.signs 19 0xa1769162a6419231a1769162a6419231a1769162a641923191629231a1769162a64176217120))).map Grid.toRows)
private def box23817_10_gram28_run0 : Option (Grid 12) := box23817_10_gram28_run0Rows.map Grid.ofRows
private theorem box23817_10_gram28_run0_eq : (box23817_10_gram24_right.bind (run row23817Orientation.signs 19 0xa1769162a6419231a1769162a6419231a1769162a641923191629231a1769162a64176217120)) = box23817_10_gram28_run0 := by decide +kernel

private theorem box23817_10_gram28_run : box23817_10_gram24_right.bind (run row23817Orientation.signs 19 0xa1769162a6419231a1769162a6419231a1769162a641923191629231a1769162a64176217120) = box23817_10_gram28_run0 :=
  box23817_10_gram28_run0_eq

private def box23817_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram28_run0 0 0 1 2 (78802325494242) false).map Grid.toRows)
private def box23817_10_gram28_left : Option (Grid 12) := box23817_10_gram28_leftRows.map Grid.ofRows
private theorem box23817_10_gram28_left_eq : splitChild? row23817Orientation.signs box23817_10_gram28_run0 0 0 1 2 (78802325494242) false = box23817_10_gram28_left := by decide +kernel

private def box23817_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram28_run0 0 0 1 2 (78802325494242) true).map Grid.toRows)
private def box23817_10_gram28_right : Option (Grid 12) := box23817_10_gram28_rightRows.map Grid.ofRows
private theorem box23817_10_gram28_right_eq : splitChild? row23817Orientation.signs box23817_10_gram28_run0 0 0 1 2 (78802325494242) true = box23817_10_gram28_right := by decide +kernel

private def box23817_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram28_left.bind (run row23817Orientation.signs 32 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162a690a07692319031b321a690a076916281328271a64192319031a176a07291628132a64192317621a276a1769162615260528271425192317621502171203210))).map Grid.toRows)
private def box23817_10_gram29_run0 : Option (Grid 12) := box23817_10_gram29_run0Rows.map Grid.ofRows
private theorem box23817_10_gram29_run0_eq : (box23817_10_gram28_left.bind (run row23817Orientation.signs 32 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162a690a07692319031b321a690a076916281328271a64192319031a176a07291628132a64192317621a276a1769162615260528271425192317621502171203210)) = box23817_10_gram29_run0 := by decide +kernel

private def box23817_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram29_run0.bind (run row23817Orientation.signs 32 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162))).map Grid.toRows)
private def box23817_10_gram29_run32 : Option (Grid 12) := box23817_10_gram29_run32Rows.map Grid.ofRows
private theorem box23817_10_gram29_run32_eq : (box23817_10_gram29_run0.bind (run row23817Orientation.signs 32 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162)) = box23817_10_gram29_run32 := by decide +kernel

private def box23817_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram29_run32.bind (run row23817Orientation.signs 6 0x914343b2b382916282b18271))).map Grid.toRows)
private def box23817_10_gram29_run64 : Option (Grid 12) := box23817_10_gram29_run64Rows.map Grid.ofRows
private theorem box23817_10_gram29_run64_eq : (box23817_10_gram29_run32.bind (run row23817Orientation.signs 6 0x914343b2b382916282b18271)) = box23817_10_gram29_run64 := by decide +kernel

private theorem box23817_10_gram29_run : box23817_10_gram28_left.bind (run row23817Orientation.signs 70 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162a690a07692319031b321a690a076916281328271a64192319031a176a07291628132a64192317621a276a1769162615260528271425192317621502171203210) = box23817_10_gram29_run64 :=
  run_from_eq row23817Orientation.signs 32 38 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162a690a07692319031b321a690a076916281328271a64192319031a176a07291628132a64192317621a276a1769162615260528271425192317621502171203210 box23817_10_gram29_run0_eq (run_from_eq row23817Orientation.signs 32 6 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162 box23817_10_gram29_run32_eq (box23817_10_gram29_run64_eq))

def box23817_10_gram29 : Tree 12 := .close 70 0x914343b2b382916282b18271b26142619231432194a064a0a69081b6a0769043b142b1328132867182714261a0614061432194a064a0a690a176a07642614061903164a0a690a076b3829162a690a07692319031b321a690a076916281328271a64192319031a176a07291628132a64192317621a276a1769162615260528271425192317621502171203210
private theorem box23817_10_gram29_checked : box23817_10_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram29_run (by decide +kernel)

private def box23817_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram28_right.bind (run row23817Orientation.signs 32 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271923190314321a690a076a072916242614061a64192319031762164216321a276a1769162635261526052753242514051a6419231762173215321502171203210))).map Grid.toRows)
private def box23817_10_gram30_run0 : Option (Grid 12) := box23817_10_gram30_run0Rows.map Grid.ofRows
private theorem box23817_10_gram30_run0_eq : (box23817_10_gram28_right.bind (run row23817Orientation.signs 32 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271923190314321a690a076a072916242614061a64192319031762164216321a276a1769162635261526052753242514051a6419231762173215321502171203210)) = box23817_10_gram30_run0 := by decide +kernel

private def box23817_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram30_run0.bind (run row23817Orientation.signs 32 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271))).map Grid.toRows)
private def box23817_10_gram30_run32 : Option (Grid 12) := box23817_10_gram30_run32Rows.map Grid.ofRows
private theorem box23817_10_gram30_run32_eq : (box23817_10_gram30_run0.bind (run row23817Orientation.signs 32 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271)) = box23817_10_gram30_run32 := by decide +kernel

private def box23817_10_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram30_run32.bind (run row23817Orientation.signs 30 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162))).map Grid.toRows)
private def box23817_10_gram30_run64 : Option (Grid 12) := box23817_10_gram30_run64Rows.map Grid.ofRows
private theorem box23817_10_gram30_run64_eq : (box23817_10_gram30_run32.bind (run row23817Orientation.signs 30 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162)) = box23817_10_gram30_run64 := by decide +kernel

private theorem box23817_10_gram30_run : box23817_10_gram28_right.bind (run row23817Orientation.signs 94 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271923190314321a690a076a072916242614061a64192319031762164216321a276a1769162635261526052753242514051a6419231762173215321502171203210) = box23817_10_gram30_run64 :=
  run_from_eq row23817Orientation.signs 32 62 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271923190314321a690a076a072916242614061a64192319031762164216321a276a1769162635261526052753242514051a6419231762173215321502171203210 box23817_10_gram30_run0_eq (run_from_eq row23817Orientation.signs 32 30 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271 box23817_10_gram30_run32_eq (box23817_10_gram30_run64_eq))

def box23817_10_gram30 : Tree 12 := .close 94 0xa64064b884b640b6a07686b46493b083945384b2b3829562b342843254328271b2614261a0619231432194a064a0a690a640a176a076a67590439162b142b132813280328671827143614261a0614061a541923194a064a0a690a640a576a176a076b382916281328271a56192319031b321a690a076916281328271923190314321a690a076a072916242614061a64192319031762164216321a276a1769162635261526052753242514051a6419231762173215321502171203210
private theorem box23817_10_gram30_checked : box23817_10_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram30_run (by decide +kernel)

def box23817_10_gram28 : Tree 12 := .split 19 0xa1769162a6419231a1769162a6419231a1769162a641923191629231a1769162a64176217120 1 2 (78802325494242) box23817_10_gram29 box23817_10_gram30
private theorem box23817_10_gram28_checked : box23817_10_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram28_run box23817_10_gram28_left_eq box23817_10_gram28_right_eq box23817_10_gram29_checked box23817_10_gram30_checked

def box23817_10_gram24 : Tree 12 := .split 4 0x5461925361523210 0 7 (161993805895998) box23817_10_gram25 box23817_10_gram28
private theorem box23817_10_gram24_checked : box23817_10_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram24_run box23817_10_gram24_left_eq box23817_10_gram24_right_eq box23817_10_gram25_checked box23817_10_gram28_checked

def box23817_10_gram22 : Tree 12 := .split 0 0x0 1 2 (72228467835444) box23817_10_gram23 box23817_10_gram24
private theorem box23817_10_gram22_checked : box23817_10_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram22_run box23817_10_gram22_left_eq box23817_10_gram22_right_eq box23817_10_gram23_checked box23817_10_gram24_checked

def box23817_10_gram12 : Tree 12 := .split 3 0x605250212160 0 7 (152822231452243) box23817_10_gram13 box23817_10_gram22
theorem box23817_10_gram12_checked : box23817_10_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram12_run box23817_10_gram12_left_eq box23817_10_gram12_right_eq box23817_10_gram13_checked box23817_10_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
