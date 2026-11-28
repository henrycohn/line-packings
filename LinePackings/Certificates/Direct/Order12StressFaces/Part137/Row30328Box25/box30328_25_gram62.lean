module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram44_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram62_run0 : Option (Grid 12) := box30328_25_gram62_run0Rows.map Grid.ofRows
private theorem box30328_25_gram62_run0_eq : (box30328_25_gram44_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_25_gram62_run0 := by decide +kernel

private theorem box30328_25_gram62_run : box30328_25_gram44_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_25_gram62_run0 :=
  box30328_25_gram62_run0_eq

private def box30328_25_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram62_run0 0 0 0 5 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram62_left : Option (Grid 12) := box30328_25_gram62_leftRows.map Grid.ofRows
private theorem box30328_25_gram62_left_eq : splitChild? row30328Orientation.signs box30328_25_gram62_run0 0 0 0 5 (106521794291261) false = box30328_25_gram62_left := by decide +kernel

private def box30328_25_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram62_run0 0 0 0 5 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram62_right : Option (Grid 12) := box30328_25_gram62_rightRows.map Grid.ofRows
private theorem box30328_25_gram62_right_eq : splitChild? row30328Orientation.signs box30328_25_gram62_run0 0 0 0 5 (106521794291261) true = box30328_25_gram62_right := by decide +kernel

private def box30328_25_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram62_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_25_gram63_run0 : Option (Grid 12) := box30328_25_gram63_run0Rows.map Grid.ofRows
private theorem box30328_25_gram63_run0_eq : (box30328_25_gram62_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_25_gram63_run0 := by decide +kernel

private theorem box30328_25_gram63_run : box30328_25_gram62_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_25_gram63_run0 :=
  box30328_25_gram63_run0_eq

private def box30328_25_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram63_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram63_left : Option (Grid 12) := box30328_25_gram63_leftRows.map Grid.ofRows
private theorem box30328_25_gram63_left_eq : splitChild? row30328Orientation.signs box30328_25_gram63_run0 0 0 0 7 (106521794291261) false = box30328_25_gram63_left := by decide +kernel

private def box30328_25_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram63_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram63_right : Option (Grid 12) := box30328_25_gram63_rightRows.map Grid.ofRows
private theorem box30328_25_gram63_right_eq : splitChild? row30328Orientation.signs box30328_25_gram63_run0 0 0 0 7 (106521794291261) true = box30328_25_gram63_right := by decide +kernel

private def box30328_25_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram63_left.bind (run row30328Orientation.signs 15 0x50717150713031707120312072b53172b271721071a5a172327071207210))).map Grid.toRows)
private def box30328_25_gram64_run0 : Option (Grid 12) := box30328_25_gram64_run0Rows.map Grid.ofRows
private theorem box30328_25_gram64_run0_eq : (box30328_25_gram63_left.bind (run row30328Orientation.signs 15 0x50717150713031707120312072b53172b271721071a5a172327071207210)) = box30328_25_gram64_run0 := by decide +kernel

private theorem box30328_25_gram64_run : box30328_25_gram63_left.bind (run row30328Orientation.signs 15 0x50717150713031707120312072b53172b271721071a5a172327071207210) = box30328_25_gram64_run0 :=
  box30328_25_gram64_run0_eq

def box30328_25_gram64 : Tree 12 := .close 15 0x50717150713031707120312072b53172b271721071a5a172327071207210
private theorem box30328_25_gram64_checked : box30328_25_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram63_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram64_run (by decide +kernel)

private def box30328_25_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram63_right.bind (run row30328Orientation.signs 32 0x65838563637276326532321063b886536372635265b031505320321053b731b7b073b3a08650b0736572a372a0726072b052b27132707120721071a5a12071203120b3a78073a372a072327072307210))).map Grid.toRows)
private def box30328_25_gram65_run0 : Option (Grid 12) := box30328_25_gram65_run0Rows.map Grid.ofRows
private theorem box30328_25_gram65_run0_eq : (box30328_25_gram63_right.bind (run row30328Orientation.signs 32 0x65838563637276326532321063b886536372635265b031505320321053b731b7b073b3a08650b0736572a372a0726072b052b27132707120721071a5a12071203120b3a78073a372a072327072307210)) = box30328_25_gram65_run0 := by decide +kernel

private def box30328_25_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram65_run0.bind (run row30328Orientation.signs 8 0x65838563637276326532321063b88653))).map Grid.toRows)
private def box30328_25_gram65_run32 : Option (Grid 12) := box30328_25_gram65_run32Rows.map Grid.ofRows
private theorem box30328_25_gram65_run32_eq : (box30328_25_gram65_run0.bind (run row30328Orientation.signs 8 0x65838563637276326532321063b88653)) = box30328_25_gram65_run32 := by decide +kernel

private theorem box30328_25_gram65_run : box30328_25_gram63_right.bind (run row30328Orientation.signs 40 0x65838563637276326532321063b886536372635265b031505320321053b731b7b073b3a08650b0736572a372a0726072b052b27132707120721071a5a12071203120b3a78073a372a072327072307210) = box30328_25_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x65838563637276326532321063b886536372635265b031505320321053b731b7b073b3a08650b0736572a372a0726072b052b27132707120721071a5a12071203120b3a78073a372a072327072307210 box30328_25_gram65_run0_eq (box30328_25_gram65_run32_eq)

def box30328_25_gram65 : Tree 12 := .close 40 0x65838563637276326532321063b886536372635265b031505320321053b731b7b073b3a08650b0736572a372a0726072b052b27132707120721071a5a12071203120b3a78073a372a072327072307210
private theorem box30328_25_gram65_checked : box30328_25_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram63_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram65_run (by decide +kernel)

def box30328_25_gram63 : Tree 12 := .split 2 0xa0512150 0 7 (106521794291261) box30328_25_gram64 box30328_25_gram65
private theorem box30328_25_gram63_checked : box30328_25_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram62_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram63_run box30328_25_gram63_left_eq box30328_25_gram63_right_eq box30328_25_gram64_checked box30328_25_gram65_checked

private def box30328_25_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram62_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_25_gram66_run0 : Option (Grid 12) := box30328_25_gram66_run0Rows.map Grid.ofRows
private theorem box30328_25_gram66_run0_eq : (box30328_25_gram62_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_25_gram66_run0 := by decide +kernel

private theorem box30328_25_gram66_run : box30328_25_gram62_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_25_gram66_run0 :=
  box30328_25_gram66_run0_eq

private def box30328_25_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram66_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram66_left : Option (Grid 12) := box30328_25_gram66_leftRows.map Grid.ofRows
private theorem box30328_25_gram66_left_eq : splitChild? row30328Orientation.signs box30328_25_gram66_run0 0 0 0 7 (106521794291261) false = box30328_25_gram66_left := by decide +kernel

private def box30328_25_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram66_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram66_right : Option (Grid 12) := box30328_25_gram66_rightRows.map Grid.ofRows
private theorem box30328_25_gram66_right_eq : splitChild? row30328Orientation.signs box30328_25_gram66_run0 0 0 0 7 (106521794291261) true = box30328_25_gram66_right := by decide +kernel

private def box30328_25_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram66_left.bind (run row30328Orientation.signs 32 0x8065658380738563876263526052653263b86583865386baa8538253a3726372823053203210a8b78073875365b0317053b731b7b0736072b3a072b5a372a072b052b271a0513270721071a5b073b3a2a372a172327071207210))).map Grid.toRows)
private def box30328_25_gram67_run0 : Option (Grid 12) := box30328_25_gram67_run0Rows.map Grid.ofRows
private theorem box30328_25_gram67_run0_eq : (box30328_25_gram66_left.bind (run row30328Orientation.signs 32 0x8065658380738563876263526052653263b86583865386baa8538253a3726372823053203210a8b78073875365b0317053b731b7b0736072b3a072b5a372a072b052b271a0513270721071a5b073b3a2a372a172327071207210)) = box30328_25_gram67_run0 := by decide +kernel

private def box30328_25_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram67_run0.bind (run row30328Orientation.signs 13 0x8065658380738563876263526052653263b86583865386baa853))).map Grid.toRows)
private def box30328_25_gram67_run32 : Option (Grid 12) := box30328_25_gram67_run32Rows.map Grid.ofRows
private theorem box30328_25_gram67_run32_eq : (box30328_25_gram67_run0.bind (run row30328Orientation.signs 13 0x8065658380738563876263526052653263b86583865386baa853)) = box30328_25_gram67_run32 := by decide +kernel

private theorem box30328_25_gram67_run : box30328_25_gram66_left.bind (run row30328Orientation.signs 45 0x8065658380738563876263526052653263b86583865386baa8538253a3726372823053203210a8b78073875365b0317053b731b7b0736072b3a072b5a372a072b052b271a0513270721071a5b073b3a2a372a172327071207210) = box30328_25_gram67_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8065658380738563876263526052653263b86583865386baa8538253a3726372823053203210a8b78073875365b0317053b731b7b0736072b3a072b5a372a072b052b271a0513270721071a5b073b3a2a372a172327071207210 box30328_25_gram67_run0_eq (box30328_25_gram67_run32_eq)

def box30328_25_gram67 : Tree 12 := .close 45 0x8065658380738563876263526052653263b86583865386baa8538253a3726372823053203210a8b78073875365b0317053b731b7b0736072b3a072b5a372a072b052b271a0513270721071a5b073b3a2a372a172327071207210
private theorem box30328_25_gram67_checked : box30328_25_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram67_run (by decide +kernel)

private def box30328_25_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram66_right.bind (run row30328Orientation.signs 32 0x80656583807385638762536263526052653263b882b66583865382536372b3528650823063205320321080738753605265b031505320b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_25_gram68_run0 : Option (Grid 12) := box30328_25_gram68_run0Rows.map Grid.ofRows
private theorem box30328_25_gram68_run0_eq : (box30328_25_gram66_right.bind (run row30328Orientation.signs 32 0x80656583807385638762536263526052653263b882b66583865382536372b3528650823063205320321080738753605265b031505320b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a2a372a072327072507230)) = box30328_25_gram68_run0 := by decide +kernel

private def box30328_25_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram68_run0.bind (run row30328Orientation.signs 19 0x80656583807385638762536263526052653263b882b66583865382536372b352865082306320))).map Grid.toRows)
private def box30328_25_gram68_run32 : Option (Grid 12) := box30328_25_gram68_run32Rows.map Grid.ofRows
private theorem box30328_25_gram68_run32_eq : (box30328_25_gram68_run0.bind (run row30328Orientation.signs 19 0x80656583807385638762536263526052653263b882b66583865382536372b352865082306320)) = box30328_25_gram68_run32 := by decide +kernel

private theorem box30328_25_gram68_run : box30328_25_gram66_right.bind (run row30328Orientation.signs 51 0x80656583807385638762536263526052653263b882b66583865382536372b3528650823063205320321080738753605265b031505320b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a2a372a072327072507230) = box30328_25_gram68_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x80656583807385638762536263526052653263b882b66583865382536372b3528650823063205320321080738753605265b031505320b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a2a372a072327072507230 box30328_25_gram68_run0_eq (box30328_25_gram68_run32_eq)

def box30328_25_gram68 : Tree 12 := .close 51 0x80656583807385638762536263526052653263b882b66583865382536372b3528650823063205320321080738753605265b031505320b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a2a372a072327072507230
private theorem box30328_25_gram68_checked : box30328_25_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram68_run (by decide +kernel)

def box30328_25_gram66 : Tree 12 := .split 2 0x31202150 0 7 (106521794291261) box30328_25_gram67 box30328_25_gram68
private theorem box30328_25_gram66_checked : box30328_25_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram66_run box30328_25_gram66_left_eq box30328_25_gram66_right_eq box30328_25_gram67_checked box30328_25_gram68_checked

def box30328_25_gram62 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (106521794291261) box30328_25_gram63 box30328_25_gram66
theorem box30328_25_gram62_checked : box30328_25_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram44_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram62_run box30328_25_gram62_left_eq box30328_25_gram62_right_eq box30328_25_gram63_checked box30328_25_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
