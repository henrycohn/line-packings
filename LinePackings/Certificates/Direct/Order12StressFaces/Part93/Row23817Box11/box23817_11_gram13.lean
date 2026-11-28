module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11.Bounds

/-! # Gram checks for row 23817 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_11_gram13_run : box23817_11_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram12_left

private def box23817_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram12_left 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23817_11_gram13_left : Option (Grid 12) := box23817_11_gram13_leftRows.map Grid.ofRows
private theorem box23817_11_gram13_left_eq : splitChild? row23817Orientation.signs box23817_11_gram12_left 0 0 1 2 (73133916978265) false = box23817_11_gram13_left := by decide +kernel

private def box23817_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram12_left 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23817_11_gram13_right : Option (Grid 12) := box23817_11_gram13_rightRows.map Grid.ofRows
private theorem box23817_11_gram13_right_eq : splitChild? row23817Orientation.signs box23817_11_gram12_left 0 0 1 2 (73133916978265) true = box23817_11_gram13_right := by decide +kernel

private def box23817_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram13_left.bind (run row23817Orientation.signs 32 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620a176a07691626052a64192319031762150217160a176a0439162a641923143212160762071209163915321536352605242613251532150219160216061204210))).map Grid.toRows)
private def box23817_11_gram14_run0 : Option (Grid 12) := box23817_11_gram14_run0Rows.map Grid.ofRows
private theorem box23817_11_gram14_run0_eq : (box23817_11_gram13_left.bind (run row23817Orientation.signs 32 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620a176a07691626052a64192319031762150217160a176a0439162a641923143212160762071209163915321536352605242613251532150219160216061204210)) = box23817_11_gram14_run0 := by decide +kernel

private def box23817_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram14_run0.bind (run row23817Orientation.signs 32 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620))).map Grid.toRows)
private def box23817_11_gram14_run32 : Option (Grid 12) := box23817_11_gram14_run32Rows.map Grid.ofRows
private theorem box23817_11_gram14_run32_eq : (box23817_11_gram14_run0.bind (run row23817Orientation.signs 32 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620)) = box23817_11_gram14_run32 := by decide +kernel

private def box23817_11_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram14_run32.bind (run row23817Orientation.signs 8 0x76a1a690a1607160a6407620a0769043))).map Grid.toRows)
private def box23817_11_gram14_run64 : Option (Grid 12) := box23817_11_gram14_run64Rows.map Grid.ofRows
private theorem box23817_11_gram14_run64_eq : (box23817_11_gram14_run32.bind (run row23817Orientation.signs 8 0x76a1a690a1607160a6407620a0769043)) = box23817_11_gram14_run64 := by decide +kernel

private theorem box23817_11_gram14_run : box23817_11_gram13_left.bind (run row23817Orientation.signs 72 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620a176a07691626052a64192319031762150217160a176a0439162a641923143212160762071209163915321536352605242613251532150219160216061204210) = box23817_11_gram14_run64 :=
  run_from_eq row23817Orientation.signs 32 40 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620a176a07691626052a64192319031762150217160a176a0439162a641923143212160762071209163915321536352605242613251532150219160216061204210 box23817_11_gram14_run0_eq (run_from_eq row23817Orientation.signs 32 8 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620 box23817_11_gram14_run32_eq (box23817_11_gram14_run64_eq))

def box23817_11_gram14 : Tree 12 := .close 72 0x76a1a690a1607160a6407620a0769043605276a1a06140614321502194a064a0a690a176a0769043a6714261a06140616421432194a064a0a690a176a0764261a061406190317621a690716021607620a176a07691626052a64192319031762150217160a176a0439162a641923143212160762071209163915321536352605242613251532150219160216061204210
private theorem box23817_11_gram14_checked : box23817_11_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram14_run (by decide +kernel)

private def box23817_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram13_right.bind (run row23817Orientation.signs 5 0x91625461925361523210))).map Grid.toRows)
private def box23817_11_gram15_run0 : Option (Grid 12) := box23817_11_gram15_run0Rows.map Grid.ofRows
private theorem box23817_11_gram15_run0_eq : (box23817_11_gram13_right.bind (run row23817Orientation.signs 5 0x91625461925361523210)) = box23817_11_gram15_run0 := by decide +kernel

private theorem box23817_11_gram15_run : box23817_11_gram13_right.bind (run row23817Orientation.signs 5 0x91625461925361523210) = box23817_11_gram15_run0 :=
  box23817_11_gram15_run0_eq

private def box23817_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram15_run0 0 0 0 7 (144265098353484) false).map Grid.toRows)
private def box23817_11_gram15_left : Option (Grid 12) := box23817_11_gram15_leftRows.map Grid.ofRows
private theorem box23817_11_gram15_left_eq : splitChild? row23817Orientation.signs box23817_11_gram15_run0 0 0 0 7 (144265098353484) false = box23817_11_gram15_left := by decide +kernel

private def box23817_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram15_run0 0 0 0 7 (144265098353484) true).map Grid.toRows)
private def box23817_11_gram15_right : Option (Grid 12) := box23817_11_gram15_rightRows.map Grid.ofRows
private theorem box23817_11_gram15_right_eq : splitChild? row23817Orientation.signs box23817_11_gram15_run0 0 0 0 7 (144265098353484) true = box23817_11_gram15_right := by decide +kernel

private def box23817_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram15_left.bind (run row23817Orientation.signs 18 0xa64191629231a1769162a6419231a1769162a64192319162923191629231762176207120))).map Grid.toRows)
private def box23817_11_gram16_run0 : Option (Grid 12) := box23817_11_gram16_run0Rows.map Grid.ofRows
private theorem box23817_11_gram16_run0_eq : (box23817_11_gram15_left.bind (run row23817Orientation.signs 18 0xa64191629231a1769162a6419231a1769162a64192319162923191629231762176207120)) = box23817_11_gram16_run0 := by decide +kernel

private theorem box23817_11_gram16_run : box23817_11_gram15_left.bind (run row23817Orientation.signs 18 0xa64191629231a1769162a6419231a1769162a64192319162923191629231762176207120) = box23817_11_gram16_run0 :=
  box23817_11_gram16_run0_eq

private def box23817_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram16_run0 0 0 1 2 (79657892835730) false).map Grid.toRows)
private def box23817_11_gram16_left : Option (Grid 12) := box23817_11_gram16_leftRows.map Grid.ofRows
private theorem box23817_11_gram16_left_eq : splitChild? row23817Orientation.signs box23817_11_gram16_run0 0 0 1 2 (79657892835730) false = box23817_11_gram16_left := by decide +kernel

private def box23817_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram16_run0 0 0 1 2 (79657892835730) true).map Grid.toRows)
private def box23817_11_gram16_right : Option (Grid 12) := box23817_11_gram16_rightRows.map Grid.ofRows
private theorem box23817_11_gram16_right_eq : splitChild? row23817Orientation.signs box23817_11_gram16_run0 0 0 1 2 (79657892835730) true = box23817_11_gram16_right := by decide +kernel

private def box23817_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram16_left.bind (run row23817Orientation.signs 32 0xa693a372a671a23176a0a69076a963a9a396a296a096a176a076a6939753a3729562a67192319031762163217620a396a296916263526152605275327132a67192317621732163215321502171203210))).map Grid.toRows)
private def box23817_11_gram17_run0 : Option (Grid 12) := box23817_11_gram17_run0Rows.map Grid.ofRows
private theorem box23817_11_gram17_run0_eq : (box23817_11_gram16_left.bind (run row23817Orientation.signs 32 0xa693a372a671a23176a0a69076a963a9a396a296a096a176a076a6939753a3729562a67192319031762163217620a396a296916263526152605275327132a67192317621732163215321502171203210)) = box23817_11_gram17_run0 := by decide +kernel

private def box23817_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram17_run0.bind (run row23817Orientation.signs 8 0xa693a372a671a23176a0a69076a963a9))).map Grid.toRows)
private def box23817_11_gram17_run32 : Option (Grid 12) := box23817_11_gram17_run32Rows.map Grid.ofRows
private theorem box23817_11_gram17_run32_eq : (box23817_11_gram17_run0.bind (run row23817Orientation.signs 8 0xa693a372a671a23176a0a69076a963a9)) = box23817_11_gram17_run32 := by decide +kernel

private theorem box23817_11_gram17_run : box23817_11_gram16_left.bind (run row23817Orientation.signs 40 0xa693a372a671a23176a0a69076a963a9a396a296a096a176a076a6939753a3729562a67192319031762163217620a396a296916263526152605275327132a67192317621732163215321502171203210) = box23817_11_gram17_run32 :=
  run_from_eq row23817Orientation.signs 32 8 0xa693a372a671a23176a0a69076a963a9a396a296a096a176a076a6939753a3729562a67192319031762163217620a396a296916263526152605275327132a67192317621732163215321502171203210 box23817_11_gram17_run0_eq (box23817_11_gram17_run32_eq)

def box23817_11_gram17 : Tree 12 := .close 40 0xa693a372a671a23176a0a69076a963a9a396a296a096a176a076a6939753a3729562a67192319031762163217620a396a296916263526152605275327132a67192317621732163215321502171203210
private theorem box23817_11_gram17_checked : box23817_11_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram17_run (by decide +kernel)

private def box23817_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram16_right.bind (run row23817Orientation.signs 19 0x639797a6a6939753a372a6717621a396a296635261527132a671923176217321532171203210))).map Grid.toRows)
private def box23817_11_gram18_run0 : Option (Grid 12) := box23817_11_gram18_run0Rows.map Grid.ofRows
private theorem box23817_11_gram18_run0_eq : (box23817_11_gram16_right.bind (run row23817Orientation.signs 19 0x639797a6a6939753a372a6717621a396a296635261527132a671923176217321532171203210)) = box23817_11_gram18_run0 := by decide +kernel

private theorem box23817_11_gram18_run : box23817_11_gram16_right.bind (run row23817Orientation.signs 19 0x639797a6a6939753a372a6717621a396a296635261527132a671923176217321532171203210) = box23817_11_gram18_run0 :=
  box23817_11_gram18_run0_eq

def box23817_11_gram18 : Tree 12 := .close 19 0x639797a6a6939753a372a6717621a396a296635261527132a671923176217321532171203210
private theorem box23817_11_gram18_checked : box23817_11_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram18_run (by decide +kernel)

def box23817_11_gram16 : Tree 12 := .split 18 0xa64191629231a1769162a6419231a1769162a64192319162923191629231762176207120 1 2 (79657892835730) box23817_11_gram17 box23817_11_gram18
private theorem box23817_11_gram16_checked : box23817_11_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box23817_11_gram16_run box23817_11_gram16_left_eq box23817_11_gram16_right_eq box23817_11_gram17_checked box23817_11_gram18_checked

private def box23817_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram15_right.bind (run row23817Orientation.signs 17 0x9162a6419231a1769162a6419231a1769162a6419231916292319162923176217120))).map Grid.toRows)
private def box23817_11_gram19_run0 : Option (Grid 12) := box23817_11_gram19_run0Rows.map Grid.ofRows
private theorem box23817_11_gram19_run0_eq : (box23817_11_gram15_right.bind (run row23817Orientation.signs 17 0x9162a6419231a1769162a6419231a1769162a6419231916292319162923176217120)) = box23817_11_gram19_run0 := by decide +kernel

private theorem box23817_11_gram19_run : box23817_11_gram15_right.bind (run row23817Orientation.signs 17 0x9162a6419231a1769162a6419231a1769162a6419231916292319162923176217120) = box23817_11_gram19_run0 :=
  box23817_11_gram19_run0_eq

private def box23817_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram19_run0 0 0 1 2 (79657892835730) false).map Grid.toRows)
private def box23817_11_gram19_left : Option (Grid 12) := box23817_11_gram19_leftRows.map Grid.ofRows
private theorem box23817_11_gram19_left_eq : splitChild? row23817Orientation.signs box23817_11_gram19_run0 0 0 1 2 (79657892835730) false = box23817_11_gram19_left := by decide +kernel

private def box23817_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram19_run0 0 0 1 2 (79657892835730) true).map Grid.toRows)
private def box23817_11_gram19_right : Option (Grid 12) := box23817_11_gram19_rightRows.map Grid.ofRows
private theorem box23817_11_gram19_right_eq : splitChild? row23817Orientation.signs box23817_11_gram19_run0 0 0 1 2 (79657892835730) true = box23817_11_gram19_right := by decide +kernel

private def box23817_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram19_left.bind (run row23817Orientation.signs 32 0x706276a1a690a176a0769043a061432194a0a690a176a0764261a061903164a0a690a176a076916292319031a690a0769162a671a071a641923190317621a176916261526052425192317621502171203210))).map Grid.toRows)
private def box23817_11_gram20_run0 : Option (Grid 12) := box23817_11_gram20_run0Rows.map Grid.ofRows
private theorem box23817_11_gram20_run0_eq : (box23817_11_gram19_left.bind (run row23817Orientation.signs 32 0x706276a1a690a176a0769043a061432194a0a690a176a0764261a061903164a0a690a176a076916292319031a690a0769162a671a071a641923190317621a176916261526052425192317621502171203210)) = box23817_11_gram20_run0 := by decide +kernel

private def box23817_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram20_run0.bind (run row23817Orientation.signs 9 0x706276a1a690a176a0769043a061432194a0))).map Grid.toRows)
private def box23817_11_gram20_run32 : Option (Grid 12) := box23817_11_gram20_run32Rows.map Grid.ofRows
private theorem box23817_11_gram20_run32_eq : (box23817_11_gram20_run0.bind (run row23817Orientation.signs 9 0x706276a1a690a176a0769043a061432194a0)) = box23817_11_gram20_run32 := by decide +kernel

private theorem box23817_11_gram20_run : box23817_11_gram19_left.bind (run row23817Orientation.signs 41 0x706276a1a690a176a0769043a061432194a0a690a176a0764261a061903164a0a690a176a076916292319031a690a0769162a671a071a641923190317621a176916261526052425192317621502171203210) = box23817_11_gram20_run32 :=
  run_from_eq row23817Orientation.signs 32 9 0x706276a1a690a176a0769043a061432194a0a690a176a0764261a061903164a0a690a176a076916292319031a690a0769162a671a071a641923190317621a176916261526052425192317621502171203210 box23817_11_gram20_run0_eq (box23817_11_gram20_run32_eq)

def box23817_11_gram20 : Tree 12 := .close 41 0x706276a1a690a176a0769043a061432194a0a690a176a0764261a061903164a0a690a176a076916292319031a690a0769162a671a071a641923190317621a176916261526052425192317621502171203210
private theorem box23817_11_gram20_checked : box23817_11_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram20_run (by decide +kernel)

private def box23817_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram19_right.bind (run row23817Orientation.signs 32 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096a176a0769162923190314321a690a0769162a671a0714261a6419231903176216421a17691626352615260527532425140519231762173215321502171203210))).map Grid.toRows)
private def box23817_11_gram21_run0 : Option (Grid 12) := box23817_11_gram21_run0Rows.map Grid.ofRows
private theorem box23817_11_gram21_run0_eq : (box23817_11_gram19_right.bind (run row23817Orientation.signs 32 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096a176a0769162923190314321a690a0769162a671a0714261a6419231903176216421a17691626352615260527532425140519231762173215321502171203210)) = box23817_11_gram21_run0 := by decide +kernel

private def box23817_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram21_run0.bind (run row23817Orientation.signs 26 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096))).map Grid.toRows)
private def box23817_11_gram21_run32 : Option (Grid 12) := box23817_11_gram21_run32Rows.map Grid.ofRows
private theorem box23817_11_gram21_run32_eq : (box23817_11_gram21_run0.bind (run row23817Orientation.signs 26 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096)) = box23817_11_gram21_run32 := by decide +kernel

private theorem box23817_11_gram21_run : box23817_11_gram19_right.bind (run row23817Orientation.signs 58 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096a176a0769162923190314321a690a0769162a671a0714261a6419231903176216421a17691626352615260527532425140519231762173215321502171203210) = box23817_11_gram21_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096a176a0769162923190314321a690a0769162a671a0714261a6419231903176216421a17691626352615260527532425140519231762173215321502171203210 box23817_11_gram21_run0_eq (box23817_11_gram21_run32_eq)

def box23817_11_gram21 : Tree 12 := .close 58 0x709697a59043607276a1a541432194a0a6909576a176a07697a597539043956243614261a0614061a541923194a064a0a690a096a176a0769162923190314321a690a0769162a671a0714261a6419231903176216421a17691626352615260527532425140519231762173215321502171203210
private theorem box23817_11_gram21_checked : box23817_11_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram21_run (by decide +kernel)

def box23817_11_gram19 : Tree 12 := .split 17 0x9162a6419231a1769162a6419231a1769162a6419231916292319162923176217120 1 2 (79657892835730) box23817_11_gram20 box23817_11_gram21
private theorem box23817_11_gram19_checked : box23817_11_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_11_gram19_run box23817_11_gram19_left_eq box23817_11_gram19_right_eq box23817_11_gram20_checked box23817_11_gram21_checked

def box23817_11_gram15 : Tree 12 := .split 5 0x91625461925361523210 0 7 (144265098353484) box23817_11_gram16 box23817_11_gram19
private theorem box23817_11_gram15_checked : box23817_11_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_11_gram15_run box23817_11_gram15_left_eq box23817_11_gram15_right_eq box23817_11_gram16_checked box23817_11_gram19_checked

def box23817_11_gram13 : Tree 12 := .split 0 0x0 1 2 (73133916978265) box23817_11_gram14 box23817_11_gram15
theorem box23817_11_gram13_checked : box23817_11_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_11_gram13_run box23817_11_gram13_left_eq box23817_11_gram13_right_eq box23817_11_gram14_checked box23817_11_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
