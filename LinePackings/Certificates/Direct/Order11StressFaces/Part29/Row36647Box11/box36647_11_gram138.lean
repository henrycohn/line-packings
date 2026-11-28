module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram137_left.bind (run row36647Orientation.signs 4 0x61949154a2659564))).map Grid.toRows)
private def box36647_11_gram138_run0 : Option (Grid 11) := box36647_11_gram138_run0Rows.map Grid.ofRows
private theorem box36647_11_gram138_run0_eq : (box36647_11_gram137_left.bind (run row36647Orientation.signs 4 0x61949154a2659564)) = box36647_11_gram138_run0 := by decide +kernel

private theorem box36647_11_gram138_run : box36647_11_gram137_left.bind (run row36647Orientation.signs 4 0x61949154a2659564) = box36647_11_gram138_run0 :=
  box36647_11_gram138_run0_eq

private def box36647_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram138_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram138_left : Option (Grid 11) := box36647_11_gram138_leftRows.map Grid.ofRows
private theorem box36647_11_gram138_left_eq : splitChild? row36647Orientation.signs box36647_11_gram138_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram138_left := by decide +kernel

private def box36647_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram138_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram138_right : Option (Grid 11) := box36647_11_gram138_rightRows.map Grid.ofRows
private theorem box36647_11_gram138_right_eq : splitChild? row36647Orientation.signs box36647_11_gram138_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram138_right := by decide +kernel

private def box36647_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram138_left.bind (run row36647Orientation.signs 5 0x42a621a6a49686946154))).map Grid.toRows)
private def box36647_11_gram139_run0 : Option (Grid 11) := box36647_11_gram139_run0Rows.map Grid.ofRows
private theorem box36647_11_gram139_run0_eq : (box36647_11_gram138_left.bind (run row36647Orientation.signs 5 0x42a621a6a49686946154)) = box36647_11_gram139_run0 := by decide +kernel

private theorem box36647_11_gram139_run : box36647_11_gram138_left.bind (run row36647Orientation.signs 5 0x42a621a6a49686946154) = box36647_11_gram139_run0 :=
  box36647_11_gram139_run0_eq

private def box36647_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram139_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram139_left : Option (Grid 11) := box36647_11_gram139_leftRows.map Grid.ofRows
private theorem box36647_11_gram139_left_eq : splitChild? row36647Orientation.signs box36647_11_gram139_run0 0 0 4 5 (62136645636465) false = box36647_11_gram139_left := by decide +kernel

private def box36647_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram139_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram139_right : Option (Grid 11) := box36647_11_gram139_rightRows.map Grid.ofRows
private theorem box36647_11_gram139_right_eq : splitChild? row36647Orientation.signs box36647_11_gram139_run0 0 0 4 5 (62136645636465) true = box36647_11_gram139_right := by decide +kernel

private def box36647_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram139_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_11_gram140_run0 : Option (Grid 11) := box36647_11_gram140_run0Rows.map Grid.ofRows
private theorem box36647_11_gram140_run0_eq : (box36647_11_gram139_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_11_gram140_run0 := by decide +kernel

private theorem box36647_11_gram140_run : box36647_11_gram139_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_11_gram140_run0 :=
  box36647_11_gram140_run0_eq

private def box36647_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram140_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram140_left : Option (Grid 11) := box36647_11_gram140_leftRows.map Grid.ofRows
private theorem box36647_11_gram140_left_eq : splitChild? row36647Orientation.signs box36647_11_gram140_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram140_left := by decide +kernel

private def box36647_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram140_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram140_right : Option (Grid 11) := box36647_11_gram140_rightRows.map Grid.ofRows
private theorem box36647_11_gram140_right_eq : splitChild? row36647Orientation.signs box36647_11_gram140_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram140_right := by decide +kernel

private def box36647_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram140_left.bind (run row36647Orientation.signs 6 0x749285649254749586949564))).map Grid.toRows)
private def box36647_11_gram141_run0 : Option (Grid 11) := box36647_11_gram141_run0Rows.map Grid.ofRows
private theorem box36647_11_gram141_run0_eq : (box36647_11_gram140_left.bind (run row36647Orientation.signs 6 0x749285649254749586949564)) = box36647_11_gram141_run0 := by decide +kernel

private theorem box36647_11_gram141_run : box36647_11_gram140_left.bind (run row36647Orientation.signs 6 0x749285649254749586949564) = box36647_11_gram141_run0 :=
  box36647_11_gram141_run0_eq

private def box36647_11_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram141_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram141_left : Option (Grid 11) := box36647_11_gram141_leftRows.map Grid.ofRows
private theorem box36647_11_gram141_left_eq : splitChild? row36647Orientation.signs box36647_11_gram141_run0 0 0 5 6 (62136645636465) false = box36647_11_gram141_left := by decide +kernel

private def box36647_11_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram141_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram141_right : Option (Grid 11) := box36647_11_gram141_rightRows.map Grid.ofRows
private theorem box36647_11_gram141_right_eq : splitChild? row36647Orientation.signs box36647_11_gram141_run0 0 0 5 6 (62136645636465) true = box36647_11_gram141_right := by decide +kernel

private def box36647_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram141_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_11_gram142_run0 : Option (Grid 11) := box36647_11_gram142_run0Rows.map Grid.ofRows
private theorem box36647_11_gram142_run0_eq : (box36647_11_gram141_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021a465a2654265a1652165956461546152)) = box36647_11_gram142_run0 := by decide +kernel

private def box36647_11_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram142_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021))).map Grid.toRows)
private def box36647_11_gram142_run8 : Option (Grid 11) := box36647_11_gram142_run8Rows.map Grid.ofRows
private theorem box36647_11_gram142_run8_eq : (box36647_11_gram142_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021)) = box36647_11_gram142_run8 := by decide +kernel

private def box36647_11_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram142_run8.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964))).map Grid.toRows)
private def box36647_11_gram142_run16 : Option (Grid 11) := box36647_11_gram142_run16Rows.map Grid.ofRows
private theorem box36647_11_gram142_run16_eq : (box36647_11_gram142_run8.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964)) = box36647_11_gram142_run16 := by decide +kernel

private def box36647_11_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram142_run16.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a9))).map Grid.toRows)
private def box36647_11_gram142_run24 : Option (Grid 11) := box36647_11_gram142_run24Rows.map Grid.ofRows
private theorem box36647_11_gram142_run24_eq : (box36647_11_gram142_run16.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874282a9)) = box36647_11_gram142_run24 := by decide +kernel

private def box36647_11_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram142_run24.bind (run row36647Orientation.signs 1 0x9465))).map Grid.toRows)
private def box36647_11_gram142_run32 : Option (Grid 11) := box36647_11_gram142_run32Rows.map Grid.ofRows
private theorem box36647_11_gram142_run32_eq : (box36647_11_gram142_run24.bind (run row36647Orientation.signs 1 0x9465)) = box36647_11_gram142_run32 := by decide +kernel

private theorem box36647_11_gram142_run : box36647_11_gram141_left.bind (run row36647Orientation.signs 33 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021a465a2654265a1652165956461546152) = box36647_11_gram142_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021a465a2654265a1652165956461546152 box36647_11_gram142_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021 box36647_11_gram142_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964 box36647_11_gram142_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x9465957474517120725470837492874282a9 box36647_11_gram142_run24_eq (box36647_11_gram142_run32_eq))))

def box36647_11_gram142 : Tree 11 := .close 33 0x9465957474517120725470837492874282a980a998647254749290a1904186a4a964925472549154a0626052605140515021a465a2654265a1652165956461546152
private theorem box36647_11_gram142_checked : box36647_11_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram141_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram142_run (by decide +kernel)

private def box36647_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram141_right.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a49254725440515021a465a2654265216561546152))).map Grid.toRows)
private def box36647_11_gram143_run0 : Option (Grid 11) := box36647_11_gram143_run0Rows.map Grid.ofRows
private theorem box36647_11_gram143_run0_eq : (box36647_11_gram141_right.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a49254725440515021a465a2654265216561546152)) = box36647_11_gram143_run0 := by decide +kernel

private def box36647_11_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram143_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a492547254))).map Grid.toRows)
private def box36647_11_gram143_run8 : Option (Grid 11) := box36647_11_gram143_run8Rows.map Grid.ofRows
private theorem box36647_11_gram143_run8_eq : (box36647_11_gram143_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a492547254)) = box36647_11_gram143_run8 := by decide +kernel

private def box36647_11_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram143_run8.bind (run row36647Orientation.signs 8 0x7042407174514051502121707120715470837492874280417254))).map Grid.toRows)
private def box36647_11_gram143_run16 : Option (Grid 11) := box36647_11_gram143_run16Rows.map Grid.ofRows
private theorem box36647_11_gram143_run16_eq : (box36647_11_gram143_run8.bind (run row36647Orientation.signs 8 0x7042407174514051502121707120715470837492874280417254)) = box36647_11_gram143_run16 := by decide +kernel

private def box36647_11_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram143_run16.bind (run row36647Orientation.signs 5 0x70424071745140515021))).map Grid.toRows)
private def box36647_11_gram143_run24 : Option (Grid 11) := box36647_11_gram143_run24Rows.map Grid.ofRows
private theorem box36647_11_gram143_run24_eq : (box36647_11_gram143_run16.bind (run row36647Orientation.signs 5 0x70424071745140515021)) = box36647_11_gram143_run24 := by decide +kernel

private theorem box36647_11_gram143_run : box36647_11_gram141_right.bind (run row36647Orientation.signs 29 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a49254725440515021a465a2654265216561546152) = box36647_11_gram143_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a49254725440515021a465a2654265216561546152 box36647_11_gram143_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a492547254 box36647_11_gram143_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7042407174514051502121707120715470837492874280417254 box36647_11_gram143_run16_eq (box36647_11_gram143_run24_eq)))

def box36647_11_gram143 : Tree 11 := .close 29 0x70424071745140515021217071207154708374928742804172548154749285a682a681a686a49254725440515021a465a2654265216561546152
private theorem box36647_11_gram143_checked : box36647_11_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram141_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram143_run (by decide +kernel)

def box36647_11_gram141 : Tree 11 := .split 6 0x749285649254749586949564 5 6 (62136645636465) box36647_11_gram142 box36647_11_gram143
private theorem box36647_11_gram141_checked : box36647_11_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram140_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram141_run box36647_11_gram141_left_eq box36647_11_gram141_right_eq box36647_11_gram142_checked box36647_11_gram143_checked

private def box36647_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram140_right.bind (run row36647Orientation.signs 8 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964925472547495a4654265216595646154))).map Grid.toRows)
private def box36647_11_gram144_run0 : Option (Grid 11) := box36647_11_gram144_run0Rows.map Grid.ofRows
private theorem box36647_11_gram144_run0_eq : (box36647_11_gram140_right.bind (run row36647Orientation.signs 8 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964925472547495a4654265216595646154)) = box36647_11_gram144_run0 := by decide +kernel

private def box36647_11_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram144_run0.bind (run row36647Orientation.signs 8 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964))).map Grid.toRows)
private def box36647_11_gram144_run8 : Option (Grid 11) := box36647_11_gram144_run8Rows.map Grid.ofRows
private theorem box36647_11_gram144_run8_eq : (box36647_11_gram144_run0.bind (run row36647Orientation.signs 8 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964)) = box36647_11_gram144_run8 := by decide +kernel

private def box36647_11_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram144_run8.bind (run row36647Orientation.signs 8 0x702172547154827374928742725482737492874282a99864))).map Grid.toRows)
private def box36647_11_gram144_run16 : Option (Grid 11) := box36647_11_gram144_run16Rows.map Grid.ofRows
private theorem box36647_11_gram144_run16_eq : (box36647_11_gram144_run8.bind (run row36647Orientation.signs 8 0x702172547154827374928742725482737492874282a99864)) = box36647_11_gram144_run16 := by decide +kernel

private def box36647_11_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram144_run16.bind (run row36647Orientation.signs 4 0x7021725471548273))).map Grid.toRows)
private def box36647_11_gram144_run24 : Option (Grid 11) := box36647_11_gram144_run24Rows.map Grid.ofRows
private theorem box36647_11_gram144_run24_eq : (box36647_11_gram144_run16.bind (run row36647Orientation.signs 4 0x7021725471548273)) = box36647_11_gram144_run24 := by decide +kernel

private theorem box36647_11_gram144_run : box36647_11_gram140_right.bind (run row36647Orientation.signs 28 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964925472547495a4654265216595646154) = box36647_11_gram144_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964925472547495a4654265216595646154 box36647_11_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964 box36647_11_gram144_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x702172547154827374928742725482737492874282a99864 box36647_11_gram144_run16_eq (box36647_11_gram144_run24_eq)))

private def box36647_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram144_run24 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram144_left : Option (Grid 11) := box36647_11_gram144_leftRows.map Grid.ofRows
private theorem box36647_11_gram144_left_eq : splitChild? row36647Orientation.signs box36647_11_gram144_run24 0 0 5 6 (62136645636465) false = box36647_11_gram144_left := by decide +kernel

private def box36647_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram144_run24 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram144_right : Option (Grid 11) := box36647_11_gram144_rightRows.map Grid.ofRows
private theorem box36647_11_gram144_right_eq : splitChild? row36647Orientation.signs box36647_11_gram144_run24 0 0 5 6 (62136645636465) true = box36647_11_gram144_right := by decide +kernel

private def box36647_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram144_left.bind (run row36647Orientation.signs 8 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a265426571652165956476546154827361528742))).map Grid.toRows)
private def box36647_11_gram145_run0 : Option (Grid 11) := box36647_11_gram145_run0Rows.map Grid.ofRows
private theorem box36647_11_gram145_run0_eq : (box36647_11_gram144_left.bind (run row36647Orientation.signs 8 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a265426571652165956476546154827361528742)) = box36647_11_gram145_run0 := by decide +kernel

private def box36647_11_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram145_run0.bind (run row36647Orientation.signs 8 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a2654265))).map Grid.toRows)
private def box36647_11_gram145_run8 : Option (Grid 11) := box36647_11_gram145_run8Rows.map Grid.ofRows
private theorem box36647_11_gram145_run8_eq : (box36647_11_gram145_run0.bind (run row36647Orientation.signs 8 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a2654265)) = box36647_11_gram145_run8 := by decide +kernel

private def box36647_11_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram145_run8.bind (run row36647Orientation.signs 8 0x807370828041704182a940a881a6a96492548073a062))).map Grid.toRows)
private def box36647_11_gram145_run16 : Option (Grid 11) := box36647_11_gram145_run16Rows.map Grid.ofRows
private theorem box36647_11_gram145_run16_eq : (box36647_11_gram145_run8.bind (run row36647Orientation.signs 8 0x807370828041704182a940a881a6a96492548073a062)) = box36647_11_gram145_run16 := by decide +kernel

private def box36647_11_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram145_run16.bind (run row36647Orientation.signs 3 0x807370828041))).map Grid.toRows)
private def box36647_11_gram145_run24 : Option (Grid 11) := box36647_11_gram145_run24Rows.map Grid.ofRows
private theorem box36647_11_gram145_run24_eq : (box36647_11_gram145_run16.bind (run row36647Orientation.signs 3 0x807370828041)) = box36647_11_gram145_run24 := by decide +kernel

private theorem box36647_11_gram145_run : box36647_11_gram144_left.bind (run row36647Orientation.signs 27 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a265426571652165956476546154827361528742) = box36647_11_gram145_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a265426571652165956476546154827361528742 box36647_11_gram145_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a2654265 box36647_11_gram145_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x807370828041704182a940a881a6a96492548073a062 box36647_11_gram145_run16_eq (box36647_11_gram145_run24_eq)))

def box36647_11_gram145 : Tree 11 := .close 27 0x807370828041704182a940a881a6a96492548073a06260528742605170215021a465a265426571652165956476546154827361528742
private theorem box36647_11_gram145_checked : box36647_11_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram144_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram145_run (by decide +kernel)

private def box36647_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram144_right.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a265426571652165956491647654615470838273615287423270))).map Grid.toRows)
private def box36647_11_gram146_run0 : Option (Grid 11) := box36647_11_gram146_run0Rows.map Grid.ofRows
private theorem box36647_11_gram146_run0_eq : (box36647_11_gram144_right.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a265426571652165956491647654615470838273615287423270)) = box36647_11_gram146_run0 := by decide +kernel

private def box36647_11_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram146_run0.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a2654265716521659564))).map Grid.toRows)
private def box36647_11_gram146_run8 : Option (Grid 11) := box36647_11_gram146_run8Rows.map Grid.ofRows
private theorem box36647_11_gram146_run8_eq : (box36647_11_gram146_run0.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a2654265716521659564)) = box36647_11_gram146_run8 := by decide +kernel

private def box36647_11_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram146_run8.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a06260529842874285424051904170215021))).map Grid.toRows)
private def box36647_11_gram146_run16 : Option (Grid 11) := box36647_11_gram146_run16Rows.map Grid.ofRows
private theorem box36647_11_gram146_run16_eq : (box36647_11_gram146_run8.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a06260529842874285424051904170215021)) = box36647_11_gram146_run16 := by decide +kernel

private def box36647_11_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram146_run16.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a062))).map Grid.toRows)
private def box36647_11_gram146_run24 : Option (Grid 11) := box36647_11_gram146_run24Rows.map Grid.ofRows
private theorem box36647_11_gram146_run24_eq : (box36647_11_gram146_run16.bind (run row36647Orientation.signs 8 0x50a8a09885a650866085806586a4a084a96490548073a062)) = box36647_11_gram146_run24 := by decide +kernel

private def box36647_11_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram146_run24.bind (run row36647Orientation.signs 4 0x50a8a09885a65086))).map Grid.toRows)
private def box36647_11_gram146_run32 : Option (Grid 11) := box36647_11_gram146_run32Rows.map Grid.ofRows
private theorem box36647_11_gram146_run32_eq : (box36647_11_gram146_run24.bind (run row36647Orientation.signs 4 0x50a8a09885a65086)) = box36647_11_gram146_run32 := by decide +kernel

private theorem box36647_11_gram146_run : box36647_11_gram144_right.bind (run row36647Orientation.signs 36 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a265426571652165956491647654615470838273615287423270) = box36647_11_gram146_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a265426571652165956491647654615470838273615287423270 box36647_11_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a2654265716521659564 box36647_11_gram146_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x50a8a09885a650866085806586a4a084a96490548073a06260529842874285424051904170215021 box36647_11_gram146_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x50a8a09885a650866085806586a4a084a96490548073a062 box36647_11_gram146_run24_eq (box36647_11_gram146_run32_eq))))

def box36647_11_gram146 : Tree 11 := .close 36 0x50a8a09885a650866085806586a4a084a96490548073a0626052984287428542405190417021502182a985a6a465a265426571652165956491647654615470838273615287423270
private theorem box36647_11_gram146_checked : box36647_11_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram144_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram146_run (by decide +kernel)

def box36647_11_gram144 : Tree 11 := .split 28 0x702172547154827374928742725482737492874282a998647254749240524051502182a686a4a964925472547495a4654265216595646154 5 6 (62136645636465) box36647_11_gram145 box36647_11_gram146
private theorem box36647_11_gram144_checked : box36647_11_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram140_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram144_run box36647_11_gram144_left_eq box36647_11_gram144_right_eq box36647_11_gram145_checked box36647_11_gram146_checked

def box36647_11_gram140 : Tree 11 := .split 2 0x42654251 4 6 (-186899799350857) box36647_11_gram141 box36647_11_gram144
private theorem box36647_11_gram140_checked : box36647_11_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram139_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram140_run box36647_11_gram140_left_eq box36647_11_gram140_right_eq box36647_11_gram141_checked box36647_11_gram144_checked

private def box36647_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram139_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_11_gram147_run0 : Option (Grid 11) := box36647_11_gram147_run0Rows.map Grid.ofRows
private theorem box36647_11_gram147_run0_eq : (box36647_11_gram139_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_11_gram147_run0 := by decide +kernel

private theorem box36647_11_gram147_run : box36647_11_gram139_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_11_gram147_run0 :=
  box36647_11_gram147_run0_eq

private def box36647_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram147_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram147_left : Option (Grid 11) := box36647_11_gram147_leftRows.map Grid.ofRows
private theorem box36647_11_gram147_left_eq : splitChild? row36647Orientation.signs box36647_11_gram147_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram147_left := by decide +kernel

private def box36647_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram147_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram147_right : Option (Grid 11) := box36647_11_gram147_rightRows.map Grid.ofRows
private theorem box36647_11_gram147_right_eq : splitChild? row36647Orientation.signs box36647_11_gram147_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram147_right := by decide +kernel

private def box36647_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram147_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_11_gram148_run0 : Option (Grid 11) := box36647_11_gram148_run0Rows.map Grid.ofRows
private theorem box36647_11_gram148_run0_eq : (box36647_11_gram147_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_11_gram148_run0 := by decide +kernel

private theorem box36647_11_gram148_run : box36647_11_gram147_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_11_gram148_run0 :=
  box36647_11_gram148_run0_eq

private def box36647_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram148_run0 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram148_left : Option (Grid 11) := box36647_11_gram148_leftRows.map Grid.ofRows
private theorem box36647_11_gram148_left_eq : splitChild? row36647Orientation.signs box36647_11_gram148_run0 0 0 5 6 (62136645636465) false = box36647_11_gram148_left := by decide +kernel

private def box36647_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram148_run0 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram148_right : Option (Grid 11) := box36647_11_gram148_rightRows.map Grid.ofRows
private theorem box36647_11_gram148_right_eq : splitChild? row36647Orientation.signs box36647_11_gram148_run0 0 0 5 6 (62136645636465) true = box36647_11_gram148_right := by decide +kernel

private def box36647_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram148_left.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495a465a26592654265a165216595646154))).map Grid.toRows)
private def box36647_11_gram149_run0 : Option (Grid 11) := box36647_11_gram149_run0Rows.map Grid.ofRows
private theorem box36647_11_gram149_run0_eq : (box36647_11_gram148_left.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495a465a26592654265a165216595646154)) = box36647_11_gram149_run0 := by decide +kernel

private def box36647_11_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram149_run0.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495))).map Grid.toRows)
private def box36647_11_gram149_run8 : Option (Grid 11) := box36647_11_gram149_run8Rows.map Grid.ofRows
private theorem box36647_11_gram149_run8_eq : (box36647_11_gram149_run0.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495)) = box36647_11_gram149_run8 := by decide +kernel

private def box36647_11_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram149_run8.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a96492547254))).map Grid.toRows)
private def box36647_11_gram149_run16 : Option (Grid 11) := box36647_11_gram149_run16Rows.map Grid.ofRows
private theorem box36647_11_gram149_run16_eq : (box36647_11_gram149_run8.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a96492547254)) = box36647_11_gram149_run16 := by decide +kernel

private def box36647_11_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram149_run16.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a998647254))).map Grid.toRows)
private def box36647_11_gram149_run24 : Option (Grid 11) := box36647_11_gram149_run24Rows.map Grid.ofRows
private theorem box36647_11_gram149_run24_eq : (box36647_11_gram149_run16.bind (run row36647Orientation.signs 8 0x957474927451712070838742702182a980a998647254)) = box36647_11_gram149_run24 := by decide +kernel

private def box36647_11_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram149_run24.bind (run row36647Orientation.signs 3 0x957474927451))).map Grid.toRows)
private def box36647_11_gram149_run32 : Option (Grid 11) := box36647_11_gram149_run32Rows.map Grid.ofRows
private theorem box36647_11_gram149_run32_eq : (box36647_11_gram149_run24.bind (run row36647Orientation.signs 3 0x957474927451)) = box36647_11_gram149_run32 := by decide +kernel

private theorem box36647_11_gram149_run : box36647_11_gram148_left.bind (run row36647Orientation.signs 35 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495a465a26592654265a165216595646154) = box36647_11_gram149_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495a465a26592654265a165216595646154 box36647_11_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495 box36647_11_gram149_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a96492547254 box36647_11_gram149_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x957474927451712070838742702182a980a998647254 box36647_11_gram149_run24_eq (box36647_11_gram149_run32_eq))))

def box36647_11_gram149 : Tree 11 := .close 35 0x957474927451712070838742702182a980a9986472547154749290a1904186a4a9649254725491547492a06260525042405150217495a465a26592654265a165216595646154
private theorem box36647_11_gram149_checked : box36647_11_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram149_run (by decide +kernel)

private def box36647_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram148_right.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a0626052405150217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_11_gram150_run0 : Option (Grid 11) := box36647_11_gram150_run0Rows.map Grid.ofRows
private theorem box36647_11_gram150_run0_eq : (box36647_11_gram148_right.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a0626052405150217495a465a26542652165956461546152)) = box36647_11_gram150_run0 := by decide +kernel

private def box36647_11_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run0.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a062605240515021))).map Grid.toRows)
private def box36647_11_gram150_run8 : Option (Grid 11) := box36647_11_gram150_run8Rows.map Grid.ofRows
private theorem box36647_11_gram150_run8_eq : (box36647_11_gram150_run0.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a062605240515021)) = box36647_11_gram150_run8 := by decide +kernel

private def box36647_11_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run8.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4))).map Grid.toRows)
private def box36647_11_gram150_run16 : Option (Grid 11) := box36647_11_gram150_run16Rows.map Grid.ofRows
private theorem box36647_11_gram150_run16_eq : (box36647_11_gram150_run8.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4)) = box36647_11_gram150_run16 := by decide +kernel

private def box36647_11_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run16.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062))).map Grid.toRows)
private def box36647_11_gram150_run24 : Option (Grid 11) := box36647_11_gram150_run24Rows.map Grid.ofRows
private theorem box36647_11_gram150_run24_eq : (box36647_11_gram150_run16.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062)) = box36647_11_gram150_run24 := by decide +kernel

private def box36647_11_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run24.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a972547492907272547083))).map Grid.toRows)
private def box36647_11_gram150_run32 : Option (Grid 11) := box36647_11_gram150_run32Rows.map Grid.ofRows
private theorem box36647_11_gram150_run32_eq : (box36647_11_gram150_run24.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a972547492907272547083)) = box36647_11_gram150_run32 := by decide +kernel

private def box36647_11_gram150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run32.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a97254715474929072702171547083))).map Grid.toRows)
private def box36647_11_gram150_run40 : Option (Grid 11) := box36647_11_gram150_run40Rows.map Grid.ofRows
private theorem box36647_11_gram150_run40_eq : (box36647_11_gram150_run32.bind (run row36647Orientation.signs 8 0x64977496769476547451712072547083749287427021712080a97254715474929072702171547083)) = box36647_11_gram150_run40 := by decide +kernel

private def box36647_11_gram150_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run40.bind (run row36647Orientation.signs 8 0x649774967694765474517120725470837492874270217120))).map Grid.toRows)
private def box36647_11_gram150_run48 : Option (Grid 11) := box36647_11_gram150_run48Rows.map Grid.ofRows
private theorem box36647_11_gram150_run48_eq : (box36647_11_gram150_run40.bind (run row36647Orientation.signs 8 0x649774967694765474517120725470837492874270217120)) = box36647_11_gram150_run48 := by decide +kernel

private def box36647_11_gram150_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram150_run48.bind (run row36647Orientation.signs 4 0x6497749676947654))).map Grid.toRows)
private def box36647_11_gram150_run56 : Option (Grid 11) := box36647_11_gram150_run56Rows.map Grid.ofRows
private theorem box36647_11_gram150_run56_eq : (box36647_11_gram150_run48.bind (run row36647Orientation.signs 4 0x6497749676947654)) = box36647_11_gram150_run56 := by decide +kernel

private theorem box36647_11_gram150_run : box36647_11_gram148_right.bind (run row36647Orientation.signs 60 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a0626052405150217495a465a26542652165956461546152) = box36647_11_gram150_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a0626052405150217495a465a26542652165956461546152 box36647_11_gram150_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a062605240515021 box36647_11_gram150_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4 box36647_11_gram150_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062 box36647_11_gram150_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a972547492907272547083 box36647_11_gram150_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x64977496769476547451712072547083749287427021712080a97254715474929072702171547083 box36647_11_gram150_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x649774967694765474517120725470837492874270217120 box36647_11_gram150_run48_eq (box36647_11_gram150_run56_eq)))))))

def box36647_11_gram150 : Tree 11 := .close 60 0x64977496769476547451712072547083749287427021712080a972547154749290727021715470838742712080a9725474929072725470837492874272547492986472547492a062605290a150619041804182a681a686a4a964925472549154a0626052405150217495a465a26542652165956461546152
private theorem box36647_11_gram150_checked : box36647_11_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram150_run (by decide +kernel)

def box36647_11_gram148 : Tree 11 := .split 1 0x8694 5 6 (62136645636465) box36647_11_gram149 box36647_11_gram150
private theorem box36647_11_gram148_checked : box36647_11_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram147_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram148_run box36647_11_gram148_left_eq box36647_11_gram148_right_eq box36647_11_gram149_checked box36647_11_gram150_checked

private def box36647_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram147_right.bind (run row36647Orientation.signs 8 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a96492547254915450217495a46542652165986495646154))).map Grid.toRows)
private def box36647_11_gram151_run0 : Option (Grid 11) := box36647_11_gram151_run0Rows.map Grid.ofRows
private theorem box36647_11_gram151_run0_eq : (box36647_11_gram147_right.bind (run row36647Orientation.signs 8 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a96492547254915450217495a46542652165986495646154)) = box36647_11_gram151_run0 := by decide +kernel

private def box36647_11_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram151_run0.bind (run row36647Orientation.signs 8 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a964925472549154))).map Grid.toRows)
private def box36647_11_gram151_run8 : Option (Grid 11) := box36647_11_gram151_run8Rows.map Grid.ofRows
private theorem box36647_11_gram151_run8_eq : (box36647_11_gram151_run0.bind (run row36647Orientation.signs 8 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a964925472549154)) = box36647_11_gram151_run8 := by decide +kernel

private def box36647_11_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram151_run8.bind (run row36647Orientation.signs 8 0x82738742702132707154827374928742702172547154749272547492))).map Grid.toRows)
private def box36647_11_gram151_run16 : Option (Grid 11) := box36647_11_gram151_run16Rows.map Grid.ofRows
private theorem box36647_11_gram151_run16_eq : (box36647_11_gram151_run8.bind (run row36647Orientation.signs 8 0x82738742702132707154827374928742702172547154749272547492)) = box36647_11_gram151_run16 := by decide +kernel

private def box36647_11_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram151_run16.bind (run row36647Orientation.signs 6 0x827387427021327071548273))).map Grid.toRows)
private def box36647_11_gram151_run24 : Option (Grid 11) := box36647_11_gram151_run24Rows.map Grid.ofRows
private theorem box36647_11_gram151_run24_eq : (box36647_11_gram151_run16.bind (run row36647Orientation.signs 6 0x827387427021327071548273)) = box36647_11_gram151_run24 := by decide +kernel

private theorem box36647_11_gram151_run : box36647_11_gram147_right.bind (run row36647Orientation.signs 30 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a96492547254915450217495a46542652165986495646154) = box36647_11_gram151_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a96492547254915450217495a46542652165986495646154 box36647_11_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a964925472549154 box36647_11_gram151_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x82738742702132707154827374928742702172547154749272547492 box36647_11_gram151_run16_eq (box36647_11_gram151_run24_eq)))

private def box36647_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram151_run24 0 0 5 6 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram151_left : Option (Grid 11) := box36647_11_gram151_leftRows.map Grid.ofRows
private theorem box36647_11_gram151_left_eq : splitChild? row36647Orientation.signs box36647_11_gram151_run24 0 0 5 6 (62136645636465) false = box36647_11_gram151_left := by decide +kernel

private def box36647_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram151_run24 0 0 5 6 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram151_right : Option (Grid 11) := box36647_11_gram151_rightRows.map Grid.ofRows
private theorem box36647_11_gram151_right_eq : splitChild? row36647Orientation.signs box36647_11_gram151_run24 0 0 5 6 (62136645636465) true = box36647_11_gram151_right := by decide +kernel

private def box36647_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram151_left.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a1657165216595649164765461548273a062615260528742))).map Grid.toRows)
private def box36647_11_gram152_run0 : Option (Grid 11) := box36647_11_gram152_run0Rows.map Grid.ofRows
private theorem box36647_11_gram152_run0_eq : (box36647_11_gram151_left.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a1657165216595649164765461548273a062615260528742)) = box36647_11_gram152_run0 := by decide +kernel

private def box36647_11_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram152_run0.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a165716521659564))).map Grid.toRows)
private def box36647_11_gram152_run8 : Option (Grid 11) := box36647_11_gram152_run8Rows.map Grid.ofRows
private theorem box36647_11_gram152_run8_eq : (box36647_11_gram152_run0.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a165716521659564)) = box36647_11_gram152_run8 := by decide +kernel

private def box36647_11_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram152_run8.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a1405190417021))).map Grid.toRows)
private def box36647_11_gram152_run16 : Option (Grid 11) := box36647_11_gram152_run16Rows.map Grid.ofRows
private theorem box36647_11_gram152_run16_eq : (box36647_11_gram152_run8.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a1405190417021)) = box36647_11_gram152_run16 := by decide +kernel

private def box36647_11_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram152_run16.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a964926492549054))).map Grid.toRows)
private def box36647_11_gram152_run24 : Option (Grid 11) := box36647_11_gram152_run24Rows.map Grid.ofRows
private theorem box36647_11_gram152_run24_eq : (box36647_11_gram152_run16.bind (run row36647Orientation.signs 8 0x8041812082a980a990a840a8a964926492549054)) = box36647_11_gram152_run24 := by decide +kernel

private def box36647_11_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram152_run24.bind (run row36647Orientation.signs 2 0x80418120))).map Grid.toRows)
private def box36647_11_gram152_run32 : Option (Grid 11) := box36647_11_gram152_run32Rows.map Grid.ofRows
private theorem box36647_11_gram152_run32_eq : (box36647_11_gram152_run24.bind (run row36647Orientation.signs 2 0x80418120)) = box36647_11_gram152_run32 := by decide +kernel

private theorem box36647_11_gram152_run : box36647_11_gram151_left.bind (run row36647Orientation.signs 34 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a1657165216595649164765461548273a062615260528742) = box36647_11_gram152_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a1657165216595649164765461548273a062615260528742 box36647_11_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a165716521659564 box36647_11_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a1405190417021 box36647_11_gram152_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8041812082a980a990a840a8a964926492549054 box36647_11_gram152_run24_eq (box36647_11_gram152_run32_eq))))

def box36647_11_gram152 : Tree 11 := .close 34 0x8041812082a980a990a840a8a9649264925490548073a0626052874290a14051904170215021a465a2654265a1657165216595649164765461548273a062615260528742
private theorem box36647_11_gram152_checked : box36647_11_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram151_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram152_run (by decide +kernel)

private def box36647_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram151_right.bind (run row36647Orientation.signs 8 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164765461548273a0626152605287423270))).map Grid.toRows)
private def box36647_11_gram153_run0 : Option (Grid 11) := box36647_11_gram153_run0Rows.map Grid.ofRows
private theorem box36647_11_gram153_run0_eq : (box36647_11_gram151_right.bind (run row36647Orientation.signs 8 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164765461548273a0626152605287423270)) = box36647_11_gram153_run0 := by decide +kernel

private def box36647_11_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram153_run0.bind (run row36647Orientation.signs 8 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164))).map Grid.toRows)
private def box36647_11_gram153_run8 : Option (Grid 11) := box36647_11_gram153_run8Rows.map Grid.ofRows
private theorem box36647_11_gram153_run8_eq : (box36647_11_gram153_run0.bind (run row36647Orientation.signs 8 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164)) = box36647_11_gram153_run8 := by decide +kernel

private def box36647_11_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram153_run8.bind (run row36647Orientation.signs 8 0xa098a9648073a062a45260529842874290a1925195419041a02170215021))).map Grid.toRows)
private def box36647_11_gram153_run16 : Option (Grid 11) := box36647_11_gram153_run16Rows.map Grid.ofRows
private theorem box36647_11_gram153_run16_eq : (box36647_11_gram153_run8.bind (run row36647Orientation.signs 8 0xa098a9648073a062a45260529842874290a1925195419041a02170215021)) = box36647_11_gram153_run16 := by decide +kernel

private def box36647_11_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram153_run16.bind (run row36647Orientation.signs 7 0xa098a9648073a062a45260529842))).map Grid.toRows)
private def box36647_11_gram153_run24 : Option (Grid 11) := box36647_11_gram153_run24Rows.map Grid.ofRows
private theorem box36647_11_gram153_run24_eq : (box36647_11_gram153_run16.bind (run row36647Orientation.signs 7 0xa098a9648073a062a45260529842)) = box36647_11_gram153_run24 := by decide +kernel

private theorem box36647_11_gram153_run : box36647_11_gram151_right.bind (run row36647Orientation.signs 31 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164765461548273a0626152605287423270) = box36647_11_gram153_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164765461548273a0626152605287423270 box36647_11_gram153_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164 box36647_11_gram153_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa098a9648073a062a45260529842874290a1925195419041a02170215021 box36647_11_gram153_run16_eq (box36647_11_gram153_run24_eq)))

def box36647_11_gram153 : Tree 11 := .close 31 0xa098a9648073a062a45260529842874290a1925195419041a0217021502182a9a465a2654265a165716521659164765461548273a0626152605287423270
private theorem box36647_11_gram153_checked : box36647_11_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram151_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram153_run (by decide +kernel)

def box36647_11_gram151 : Tree 11 := .split 30 0x82738742702132707154827374928742702172547154749272547492405182a982a686a4a96492547254915450217495a46542652165986495646154 5 6 (62136645636465) box36647_11_gram152 box36647_11_gram153
private theorem box36647_11_gram151_checked : box36647_11_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram147_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram151_run box36647_11_gram151_left_eq box36647_11_gram151_right_eq box36647_11_gram152_checked box36647_11_gram153_checked

def box36647_11_gram147 : Tree 11 := .split 1 0x4251 4 6 (-186899799350857) box36647_11_gram148 box36647_11_gram151
private theorem box36647_11_gram147_checked : box36647_11_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram139_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram147_run box36647_11_gram147_left_eq box36647_11_gram147_right_eq box36647_11_gram148_checked box36647_11_gram151_checked

def box36647_11_gram139 : Tree 11 := .split 5 0x42a621a6a49686946154 4 5 (62136645636465) box36647_11_gram140 box36647_11_gram147
private theorem box36647_11_gram139_checked : box36647_11_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram139_run box36647_11_gram139_left_eq box36647_11_gram139_right_eq box36647_11_gram140_checked box36647_11_gram147_checked

private def box36647_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram138_right.bind (run row36647Orientation.signs 5 0x426542a621a695646154))).map Grid.toRows)
private def box36647_11_gram154_run0 : Option (Grid 11) := box36647_11_gram154_run0Rows.map Grid.ofRows
private theorem box36647_11_gram154_run0_eq : (box36647_11_gram138_right.bind (run row36647Orientation.signs 5 0x426542a621a695646154)) = box36647_11_gram154_run0 := by decide +kernel

private theorem box36647_11_gram154_run : box36647_11_gram138_right.bind (run row36647Orientation.signs 5 0x426542a621a695646154) = box36647_11_gram154_run0 :=
  box36647_11_gram154_run0_eq

private def box36647_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram154_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram154_left : Option (Grid 11) := box36647_11_gram154_leftRows.map Grid.ofRows
private theorem box36647_11_gram154_left_eq : splitChild? row36647Orientation.signs box36647_11_gram154_run0 0 0 4 5 (62136645636465) false = box36647_11_gram154_left := by decide +kernel

private def box36647_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram154_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram154_right : Option (Grid 11) := box36647_11_gram154_rightRows.map Grid.ofRows
private theorem box36647_11_gram154_right_eq : splitChild? row36647Orientation.signs box36647_11_gram154_run0 0 0 4 5 (62136645636465) true = box36647_11_gram154_right := by decide +kernel

private def box36647_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram154_left.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a26542659164925491546152954265424251))).map Grid.toRows)
private def box36647_11_gram155_run0 : Option (Grid 11) := box36647_11_gram155_run0Rows.map Grid.ofRows
private theorem box36647_11_gram155_run0_eq : (box36647_11_gram154_left.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a26542659164925491546152954265424251)) = box36647_11_gram155_run0 := by decide +kernel

private def box36647_11_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run0.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a265))).map Grid.toRows)
private def box36647_11_gram155_run8 : Option (Grid 11) := box36647_11_gram155_run8Rows.map Grid.ofRows
private theorem box36647_11_gram155_run8_eq : (box36647_11_gram155_run0.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a265)) = box36647_11_gram155_run8 := by decide +kernel

private def box36647_11_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run8.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a48694925472542154))).map Grid.toRows)
private def box36647_11_gram155_run16 : Option (Grid 11) := box36647_11_gram155_run16Rows.map Grid.ofRows
private theorem box36647_11_gram155_run16_eq : (box36647_11_gram155_run8.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a48694925472542154)) = box36647_11_gram155_run16 := by decide +kernel

private def box36647_11_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run16.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a452645261524052954265424051))).map Grid.toRows)
private def box36647_11_gram155_run24 : Option (Grid 11) := box36647_11_gram155_run24Rows.map Grid.ofRows
private theorem box36647_11_gram155_run24_eq : (box36647_11_gram155_run16.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a452645261524052954265424051)) = box36647_11_gram155_run24 := by decide +kernel

private def box36647_11_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run24.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492))).map Grid.toRows)
private def box36647_11_gram155_run32 : Option (Grid 11) := box36647_11_gram155_run32Rows.map Grid.ofRows
private theorem box36647_11_gram155_run32_eq : (box36647_11_gram155_run24.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492)) = box36647_11_gram155_run32 := by decide +kernel

private def box36647_11_gram155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run32.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a964))).map Grid.toRows)
private def box36647_11_gram155_run40 : Option (Grid 11) := box36647_11_gram155_run40Rows.map Grid.ofRows
private theorem box36647_11_gram155_run40_eq : (box36647_11_gram155_run32.bind (run row36647Orientation.signs 8 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a964)) = box36647_11_gram155_run40 := by decide +kernel

private def box36647_11_gram155_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run40.bind (run row36647Orientation.signs 8 0x703232717021327031203298725471542154705470838273879274928092937240529842))).map Grid.toRows)
private def box36647_11_gram155_run48 : Option (Grid 11) := box36647_11_gram155_run48Rows.map Grid.ofRows
private theorem box36647_11_gram155_run48_eq : (box36647_11_gram155_run40.bind (run row36647Orientation.signs 8 0x703232717021327031203298725471542154705470838273879274928092937240529842)) = box36647_11_gram155_run48 := by decide +kernel

private def box36647_11_gram155_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run48.bind (run row36647Orientation.signs 8 0x7032327170213270312032987254715421547054))).map Grid.toRows)
private def box36647_11_gram155_run56 : Option (Grid 11) := box36647_11_gram155_run56Rows.map Grid.ofRows
private theorem box36647_11_gram155_run56_eq : (box36647_11_gram155_run48.bind (run row36647Orientation.signs 8 0x7032327170213270312032987254715421547054)) = box36647_11_gram155_run56 := by decide +kernel

private def box36647_11_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram155_run56.bind (run row36647Orientation.signs 2 0x70323271))).map Grid.toRows)
private def box36647_11_gram155_run64 : Option (Grid 11) := box36647_11_gram155_run64Rows.map Grid.ofRows
private theorem box36647_11_gram155_run64_eq : (box36647_11_gram155_run56.bind (run row36647Orientation.signs 2 0x70323271)) = box36647_11_gram155_run64 := by decide +kernel

private theorem box36647_11_gram155_run : box36647_11_gram154_left.bind (run row36647Orientation.signs 66 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a26542659164925491546152954265424251) = box36647_11_gram155_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a26542659164925491546152954265424251 box36647_11_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a265 box36647_11_gram155_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a48694925472542154 box36647_11_gram155_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a452645261524052954265424051 box36647_11_gram155_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492 box36647_11_gram155_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a964 box36647_11_gram155_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x703232717021327031203298725471542154705470838273879274928092937240529842 box36647_11_gram155_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x7032327170213270312032987254715421547054 box36647_11_gram155_run56_eq (box36647_11_gram155_run64_eq))))))))

def box36647_11_gram155 : Tree 11 := .close 66 0x70323271702132703120329872547154215470547083827387927492809293724052984290415021327082a982a6a2654265a96498649264916472549154215470547492a462a4526452615240529542654240515021a265426586a486949254725421547492a462a4526452654295417495a26542659164925491546152954265424251
private theorem box36647_11_gram155_checked : box36647_11_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram154_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram155_run (by decide +kernel)

private def box36647_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram154_right.bind (run row36647Orientation.signs 7 0x6542425142655462645265424251))).map Grid.toRows)
private def box36647_11_gram156_run0 : Option (Grid 11) := box36647_11_gram156_run0Rows.map Grid.ofRows
private theorem box36647_11_gram156_run0_eq : (box36647_11_gram154_right.bind (run row36647Orientation.signs 7 0x6542425142655462645265424251)) = box36647_11_gram156_run0 := by decide +kernel

private theorem box36647_11_gram156_run : box36647_11_gram154_right.bind (run row36647Orientation.signs 7 0x6542425142655462645265424251) = box36647_11_gram156_run0 :=
  box36647_11_gram156_run0_eq

def box36647_11_gram156 : Tree 11 := .close 7 0x6542425142655462645265424251
private theorem box36647_11_gram156_checked : box36647_11_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram154_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram156_run (by decide +kernel)

def box36647_11_gram154 : Tree 11 := .split 5 0x426542a621a695646154 4 5 (62136645636465) box36647_11_gram155 box36647_11_gram156
private theorem box36647_11_gram154_checked : box36647_11_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram154_run box36647_11_gram154_left_eq box36647_11_gram154_right_eq box36647_11_gram155_checked box36647_11_gram156_checked

def box36647_11_gram138 : Tree 11 := .split 4 0x61949154a2659564 4 6 (-174423483979418) box36647_11_gram139 box36647_11_gram154
theorem box36647_11_gram138_checked : box36647_11_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram137_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram138_run box36647_11_gram138_left_eq box36647_11_gram138_right_eq box36647_11_gram139_checked box36647_11_gram154_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
