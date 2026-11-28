module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram52_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram72_run0 : Option (Grid 12) := box30328_26_gram72_run0Rows.map Grid.ofRows
private theorem box30328_26_gram72_run0_eq : (box30328_26_gram52_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_26_gram72_run0 := by decide +kernel

private theorem box30328_26_gram72_run : box30328_26_gram52_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_26_gram72_run0 :=
  box30328_26_gram72_run0_eq

private def box30328_26_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram72_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram72_left : Option (Grid 12) := box30328_26_gram72_leftRows.map Grid.ofRows
private theorem box30328_26_gram72_left_eq : splitChild? row30328Orientation.signs box30328_26_gram72_run0 0 0 0 5 (106910469005980) false = box30328_26_gram72_left := by decide +kernel

private def box30328_26_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram72_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram72_right : Option (Grid 12) := box30328_26_gram72_rightRows.map Grid.ofRows
private theorem box30328_26_gram72_right_eq : splitChild? row30328Orientation.signs box30328_26_gram72_run0 0 0 0 5 (106910469005980) true = box30328_26_gram72_right := by decide +kernel

private def box30328_26_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram72_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_26_gram73_run0 : Option (Grid 12) := box30328_26_gram73_run0Rows.map Grid.ofRows
private theorem box30328_26_gram73_run0_eq : (box30328_26_gram72_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_26_gram73_run0 := by decide +kernel

private theorem box30328_26_gram73_run : box30328_26_gram72_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_26_gram73_run0 :=
  box30328_26_gram73_run0_eq

private def box30328_26_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram73_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram73_left : Option (Grid 12) := box30328_26_gram73_leftRows.map Grid.ofRows
private theorem box30328_26_gram73_left_eq : splitChild? row30328Orientation.signs box30328_26_gram73_run0 0 0 0 7 (106910469005980) false = box30328_26_gram73_left := by decide +kernel

private def box30328_26_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram73_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram73_right : Option (Grid 12) := box30328_26_gram73_rightRows.map Grid.ofRows
private theorem box30328_26_gram73_right_eq : splitChild? row30328Orientation.signs box30328_26_gram73_run0 0 0 0 7 (106910469005980) true = box30328_26_gram73_right := by decide +kernel

private def box30328_26_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram73_left.bind (run row30328Orientation.signs 12 0x5071715071303120317031723270721071a5a17271207210))).map Grid.toRows)
private def box30328_26_gram74_run0 : Option (Grid 12) := box30328_26_gram74_run0Rows.map Grid.ofRows
private theorem box30328_26_gram74_run0_eq : (box30328_26_gram73_left.bind (run row30328Orientation.signs 12 0x5071715071303120317031723270721071a5a17271207210)) = box30328_26_gram74_run0 := by decide +kernel

private theorem box30328_26_gram74_run : box30328_26_gram73_left.bind (run row30328Orientation.signs 12 0x5071715071303120317031723270721071a5a17271207210) = box30328_26_gram74_run0 :=
  box30328_26_gram74_run0_eq

def box30328_26_gram74 : Tree 12 := .close 12 0x5071715071303120317031723270721071a5a17271207210
private theorem box30328_26_gram74_checked : box30328_26_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram74_run (by decide +kernel)

private def box30328_26_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram73_right.bind (run row30328Orientation.signs 32 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3a8538053a37265b031505320321053b731b7b073b3a0a372a0726072b052b271327071203120721071a5b073a051a12071208073b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_26_gram75_run0 : Option (Grid 12) := box30328_26_gram75_run0Rows.map Grid.ofRows
private theorem box30328_26_gram75_run0_eq : (box30328_26_gram73_right.bind (run row30328Orientation.signs 32 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3a8538053a37265b031505320321053b731b7b073b3a0a372a0726072b052b271327071203120721071a5b073a051a12071208073b3a2a372a072327072307210)) = box30328_26_gram75_run0 := by decide +kernel

private def box30328_26_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram75_run0.bind (run row30328Orientation.signs 17 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3))).map Grid.toRows)
private def box30328_26_gram75_run32 : Option (Grid 12) := box30328_26_gram75_run32Rows.map Grid.ofRows
private theorem box30328_26_gram75_run32_eq : (box30328_26_gram75_run0.bind (run row30328Orientation.signs 17 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3)) = box30328_26_gram75_run32 := by decide +kernel

private theorem box30328_26_gram75_run : box30328_26_gram73_right.bind (run row30328Orientation.signs 49 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3a8538053a37265b031505320321053b731b7b073b3a0a372a0726072b052b271327071203120721071a5b073a051a12071208073b3a2a372a072327072307210) = box30328_26_gram75_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3a8538053a37265b031505320321053b731b7b073b3a0a372a0726072b052b271327071203120721071a5b073a051a12071208073b3a2a372a072327072307210 box30328_26_gram75_run0_eq (box30328_26_gram75_run32_eq)

def box30328_26_gram75 : Tree 12 := .close 49 0x7652763263b87286827676b5658387538253637287b086b0865082305320321087a3a8538053a37265b031505320321053b731b7b073b3a0a372a0726072b052b271327071203120721071a5b073a051a12071208073b3a2a372a072327072307210
private theorem box30328_26_gram75_checked : box30328_26_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram75_run (by decide +kernel)

def box30328_26_gram73 : Tree 12 := .split 2 0xa0512150 0 7 (106910469005980) box30328_26_gram74 box30328_26_gram75
private theorem box30328_26_gram73_checked : box30328_26_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram73_run box30328_26_gram73_left_eq box30328_26_gram73_right_eq box30328_26_gram74_checked box30328_26_gram75_checked

private def box30328_26_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram72_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_26_gram76_run0 : Option (Grid 12) := box30328_26_gram76_run0Rows.map Grid.ofRows
private theorem box30328_26_gram76_run0_eq : (box30328_26_gram72_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_26_gram76_run0 := by decide +kernel

private theorem box30328_26_gram76_run : box30328_26_gram72_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_26_gram76_run0 :=
  box30328_26_gram76_run0_eq

private def box30328_26_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram76_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram76_left : Option (Grid 12) := box30328_26_gram76_leftRows.map Grid.ofRows
private theorem box30328_26_gram76_left_eq : splitChild? row30328Orientation.signs box30328_26_gram76_run0 0 0 0 7 (106910469005980) false = box30328_26_gram76_left := by decide +kernel

private def box30328_26_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram76_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram76_right : Option (Grid 12) := box30328_26_gram76_rightRows.map Grid.ofRows
private theorem box30328_26_gram76_right_eq : splitChild? row30328Orientation.signs box30328_26_gram76_run0 0 0 0 7 (106910469005980) true = box30328_26_gram76_right := by decide +kernel

private def box30328_26_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram76_left.bind (run row30328Orientation.signs 32 0x852082768076768580738672876260528732653263b882b66583865363a286baa853a2538253a3726372823053203210807365b0317053b731b7b0736072b3a072b5a372a072b052b271b071a0513270721071a5b073b3a2a372a172327071207210))).map Grid.toRows)
private def box30328_26_gram77_run0 : Option (Grid 12) := box30328_26_gram77_run0Rows.map Grid.ofRows
private theorem box30328_26_gram77_run0_eq : (box30328_26_gram76_left.bind (run row30328Orientation.signs 32 0x852082768076768580738672876260528732653263b882b66583865363a286baa853a2538253a3726372823053203210807365b0317053b731b7b0736072b3a072b5a372a072b052b271b071a0513270721071a5b073b3a2a372a172327071207210)) = box30328_26_gram77_run0 := by decide +kernel

private def box30328_26_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram77_run0.bind (run row30328Orientation.signs 17 0x852082768076768580738672876260528732653263b882b66583865363a286baa853))).map Grid.toRows)
private def box30328_26_gram77_run32 : Option (Grid 12) := box30328_26_gram77_run32Rows.map Grid.ofRows
private theorem box30328_26_gram77_run32_eq : (box30328_26_gram77_run0.bind (run row30328Orientation.signs 17 0x852082768076768580738672876260528732653263b882b66583865363a286baa853)) = box30328_26_gram77_run32 := by decide +kernel

private theorem box30328_26_gram77_run : box30328_26_gram76_left.bind (run row30328Orientation.signs 49 0x852082768076768580738672876260528732653263b882b66583865363a286baa853a2538253a3726372823053203210807365b0317053b731b7b0736072b3a072b5a372a072b052b271b071a0513270721071a5b073b3a2a372a172327071207210) = box30328_26_gram77_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x852082768076768580738672876260528732653263b882b66583865363a286baa853a2538253a3726372823053203210807365b0317053b731b7b0736072b3a072b5a372a072b052b271b071a0513270721071a5b073b3a2a372a172327071207210 box30328_26_gram77_run0_eq (box30328_26_gram77_run32_eq)

def box30328_26_gram77 : Tree 12 := .close 49 0x852082768076768580738672876260528732653263b882b66583865363a286baa853a2538253a3726372823053203210807365b0317053b731b7b0736072b3a072b5a372a072b052b271b071a0513270721071a5b073b3a2a372a172327071207210
private theorem box30328_26_gram77_checked : box30328_26_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram76_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram77_run (by decide +kernel)

private def box30328_26_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram76_right.bind (run row30328Orientation.signs 32 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0b25031505320321053b731b7b073b3a0b073a372a0726072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a26572a372a072327072507230))).map Grid.toRows)
private def box30328_26_gram78_run0 : Option (Grid 12) := box30328_26_gram78_run0Rows.map Grid.ofRows
private theorem box30328_26_gram78_run0_eq : (box30328_26_gram76_right.bind (run row30328Orientation.signs 32 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0b25031505320321053b731b7b073b3a0b073a372a0726072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a26572a372a072327072507230)) = box30328_26_gram78_run0 := by decide +kernel

private def box30328_26_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram78_run0.bind (run row30328Orientation.signs 32 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0))).map Grid.toRows)
private def box30328_26_gram78_run32 : Option (Grid 12) := box30328_26_gram78_run32Rows.map Grid.ofRows
private theorem box30328_26_gram78_run32_eq : (box30328_26_gram78_run0.bind (run row30328Orientation.signs 32 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0)) = box30328_26_gram78_run32 := by decide +kernel

private def box30328_26_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram78_run32.bind (run row30328Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30328_26_gram78_run64 : Option (Grid 12) := box30328_26_gram78_run64Rows.map Grid.ofRows
private theorem box30328_26_gram78_run64_eq : (box30328_26_gram78_run32.bind (run row30328Orientation.signs 1 0x8076)) = box30328_26_gram78_run64 := by decide +kernel

private theorem box30328_26_gram78_run : box30328_26_gram76_right.bind (run row30328Orientation.signs 65 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0b25031505320321053b731b7b073b3a0b073a372a0726072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a26572a372a072327072507230) = box30328_26_gram78_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0b25031505320321053b731b7b073b3a0b073a372a0726072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a26572a372a072327072507230 box30328_26_gram78_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0 box30328_26_gram78_run32_eq (box30328_26_gram78_run64_eq))

def box30328_26_gram78 : Tree 12 := .close 65 0x8076768560858765658380738563865363728762605287327632653272a063b882b665838653a2538253a3726372b3528650823063205320321080738753605265b0b25031505320321053b731b7b073b3a0b073a372a0726072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a26572a372a072327072507230
private theorem box30328_26_gram78_checked : box30328_26_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram78_run (by decide +kernel)

def box30328_26_gram76 : Tree 12 := .split 3 0xb052a0512150 0 7 (106910469005980) box30328_26_gram77 box30328_26_gram78
private theorem box30328_26_gram76_checked : box30328_26_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram76_run box30328_26_gram76_left_eq box30328_26_gram76_right_eq box30328_26_gram77_checked box30328_26_gram78_checked

def box30328_26_gram72 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (106910469005980) box30328_26_gram73 box30328_26_gram76
theorem box30328_26_gram72_checked : box30328_26_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram72_run box30328_26_gram72_left_eq box30328_26_gram72_right_eq box30328_26_gram73_checked box30328_26_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
