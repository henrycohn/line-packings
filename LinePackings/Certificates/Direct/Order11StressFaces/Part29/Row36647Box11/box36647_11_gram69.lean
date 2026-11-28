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
private def box36647_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram55_right.bind (run row36647Orientation.signs 6 0x6152425121a6619491549564))).map Grid.toRows)
private def box36647_11_gram69_run0 : Option (Grid 11) := box36647_11_gram69_run0Rows.map Grid.ofRows
private theorem box36647_11_gram69_run0_eq : (box36647_11_gram55_right.bind (run row36647Orientation.signs 6 0x6152425121a6619491549564)) = box36647_11_gram69_run0 := by decide +kernel

private theorem box36647_11_gram69_run : box36647_11_gram55_right.bind (run row36647Orientation.signs 6 0x6152425121a6619491549564) = box36647_11_gram69_run0 :=
  box36647_11_gram69_run0_eq

private def box36647_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram69_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram69_left : Option (Grid 11) := box36647_11_gram69_leftRows.map Grid.ofRows
private theorem box36647_11_gram69_left_eq : splitChild? row36647Orientation.signs box36647_11_gram69_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram69_left := by decide +kernel

private def box36647_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram69_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram69_right : Option (Grid 11) := box36647_11_gram69_rightRows.map Grid.ofRows
private theorem box36647_11_gram69_right_eq : splitChild? row36647Orientation.signs box36647_11_gram69_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram69_right := by decide +kernel

private def box36647_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram69_left.bind (run row36647Orientation.signs 3 0x2165a4968694))).map Grid.toRows)
private def box36647_11_gram70_run0 : Option (Grid 11) := box36647_11_gram70_run0Rows.map Grid.ofRows
private theorem box36647_11_gram70_run0_eq : (box36647_11_gram69_left.bind (run row36647Orientation.signs 3 0x2165a4968694)) = box36647_11_gram70_run0 := by decide +kernel

private theorem box36647_11_gram70_run : box36647_11_gram69_left.bind (run row36647Orientation.signs 3 0x2165a4968694) = box36647_11_gram70_run0 :=
  box36647_11_gram70_run0_eq

private def box36647_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram70_run0 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram70_left : Option (Grid 11) := box36647_11_gram70_leftRows.map Grid.ofRows
private theorem box36647_11_gram70_left_eq : splitChild? row36647Orientation.signs box36647_11_gram70_run0 0 0 5 6 (87089276379343) false = box36647_11_gram70_left := by decide +kernel

private def box36647_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram70_run0 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram70_right : Option (Grid 11) := box36647_11_gram70_rightRows.map Grid.ofRows
private theorem box36647_11_gram70_right_eq : splitChild? row36647Orientation.signs box36647_11_gram70_run0 0 0 5 6 (87089276379343) true = box36647_11_gram70_right := by decide +kernel

private def box36647_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram70_left.bind (run row36647Orientation.signs 7 0x312086a4a465a265216561546152))).map Grid.toRows)
private def box36647_11_gram71_run0 : Option (Grid 11) := box36647_11_gram71_run0Rows.map Grid.ofRows
private theorem box36647_11_gram71_run0_eq : (box36647_11_gram70_left.bind (run row36647Orientation.signs 7 0x312086a4a465a265216561546152)) = box36647_11_gram71_run0 := by decide +kernel

private theorem box36647_11_gram71_run : box36647_11_gram70_left.bind (run row36647Orientation.signs 7 0x312086a4a465a265216561546152) = box36647_11_gram71_run0 :=
  box36647_11_gram71_run0_eq

private def box36647_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram71_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram71_left : Option (Grid 11) := box36647_11_gram71_leftRows.map Grid.ofRows
private theorem box36647_11_gram71_left_eq : splitChild? row36647Orientation.signs box36647_11_gram71_run0 0 0 4 5 (37184014893587) false = box36647_11_gram71_left := by decide +kernel

private def box36647_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram71_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram71_right : Option (Grid 11) := box36647_11_gram71_rightRows.map Grid.ofRows
private theorem box36647_11_gram71_right_eq : splitChild? row36647Orientation.signs box36647_11_gram71_run0 0 0 4 5 (37184014893587) true = box36647_11_gram71_right := by decide +kernel

private def box36647_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram71_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6216561544251))).map Grid.toRows)
private def box36647_11_gram72_run0 : Option (Grid 11) := box36647_11_gram72_run0Rows.map Grid.ofRows
private theorem box36647_11_gram72_run0_eq : (box36647_11_gram71_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6216561544251)) = box36647_11_gram72_run0 := by decide +kernel

private theorem box36647_11_gram72_run : box36647_11_gram71_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6216561544251) = box36647_11_gram72_run0 :=
  box36647_11_gram72_run0_eq

private def box36647_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram72_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram72_left : Option (Grid 11) := box36647_11_gram72_leftRows.map Grid.ofRows
private theorem box36647_11_gram72_left_eq : splitChild? row36647Orientation.signs box36647_11_gram72_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram72_left := by decide +kernel

private def box36647_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram72_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram72_right : Option (Grid 11) := box36647_11_gram72_rightRows.map Grid.ofRows
private theorem box36647_11_gram72_right_eq : splitChild? row36647Orientation.signs box36647_11_gram72_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram72_right := by decide +kernel

private def box36647_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram72_left.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a681a67495a4654265a165869495648654))).map Grid.toRows)
private def box36647_11_gram73_run0 : Option (Grid 11) := box36647_11_gram73_run0Rows.map Grid.ofRows
private theorem box36647_11_gram73_run0_eq : (box36647_11_gram72_left.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a681a67495a4654265a165869495648654)) = box36647_11_gram73_run0 := by decide +kernel

private def box36647_11_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram73_run0.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a6))).map Grid.toRows)
private def box36647_11_gram73_run8 : Option (Grid 11) := box36647_11_gram73_run8Rows.map Grid.ofRows
private theorem box36647_11_gram73_run8_eq : (box36647_11_gram73_run0.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a6)) = box36647_11_gram73_run8 := by decide +kernel

private def box36647_11_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram73_run8.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a984986485648654))).map Grid.toRows)
private def box36647_11_gram73_run16 : Option (Grid 11) := box36647_11_gram73_run16Rows.map Grid.ofRows
private theorem box36647_11_gram73_run16_eq : (box36647_11_gram73_run8.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a984986485648654)) = box36647_11_gram73_run16 := by decide +kernel

private def box36647_11_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram73_run16.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a8))).map Grid.toRows)
private def box36647_11_gram73_run24 : Option (Grid 11) := box36647_11_gram73_run24Rows.map Grid.ofRows
private theorem box36647_11_gram73_run24_eq : (box36647_11_gram73_run16.bind (run row36647Orientation.signs 8 0x32103197918432747254815471547492938243829372327043a8)) = box36647_11_gram73_run24 := by decide +kernel

private def box36647_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram73_run24.bind (run row36647Orientation.signs 5 0x32103197918432747254))).map Grid.toRows)
private def box36647_11_gram73_run32 : Option (Grid 11) := box36647_11_gram73_run32Rows.map Grid.ofRows
private theorem box36647_11_gram73_run32_eq : (box36647_11_gram73_run24.bind (run row36647Orientation.signs 5 0x32103197918432747254)) = box36647_11_gram73_run32 := by decide +kernel

private theorem box36647_11_gram73_run : box36647_11_gram72_left.bind (run row36647Orientation.signs 37 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a681a67495a4654265a165869495648654) = box36647_11_gram73_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a681a67495a4654265a165869495648654 box36647_11_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a6 box36647_11_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a984986485648654 box36647_11_gram73_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x32103197918432747254815471547492938243829372327043a8 box36647_11_gram73_run24_eq (box36647_11_gram73_run32_eq))))

def box36647_11_gram73 : Tree 11 := .close 37 0x32103197918432747254815471547492938243829372327043a885a692a682a6a986a9849864856486547254915470838742804185a682a642a681a67495a4654265a165869495648654
private theorem box36647_11_gram73_checked : box36647_11_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram73_run (by decide +kernel)

private def box36647_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram72_right.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a67495a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_11_gram74_run0 : Option (Grid 11) := box36647_11_gram74_run0Rows.map Grid.ofRows
private theorem box36647_11_gram74_run0_eq : (box36647_11_gram72_right.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a67495a4654265a1652165956486546154)) = box36647_11_gram74_run0 := by decide +kernel

private def box36647_11_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram74_run0.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a6))).map Grid.toRows)
private def box36647_11_gram74_run8 : Option (Grid 11) := box36647_11_gram74_run8Rows.map Grid.ofRows
private theorem box36647_11_gram74_run8_eq : (box36647_11_gram74_run0.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a6)) = box36647_11_gram74_run8 := by decide +kernel

private def box36647_11_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram74_run8.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a9649864865472549154))).map Grid.toRows)
private def box36647_11_gram74_run16 : Option (Grid 11) := box36647_11_gram74_run16Rows.map Grid.ofRows
private theorem box36647_11_gram74_run16_eq : (box36647_11_gram74_run8.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a9649864865472549154)) = box36647_11_gram74_run16 := by decide +kernel

private def box36647_11_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram74_run16.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a6))).map Grid.toRows)
private def box36647_11_gram74_run24 : Option (Grid 11) := box36647_11_gram74_run24Rows.map Grid.ofRows
private theorem box36647_11_gram74_run24_eq : (box36647_11_gram74_run16.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154708382737492809290728742904185a6)) = box36647_11_gram74_run24 := by decide +kernel

private def box36647_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram74_run24.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154))).map Grid.toRows)
private def box36647_11_gram74_run32 : Option (Grid 11) := box36647_11_gram74_run32Rows.map Grid.ofRows
private theorem box36647_11_gram74_run32_eq : (box36647_11_gram74_run24.bind (run row36647Orientation.signs 8 0x80738072874274517021712082a6865472547154)) = box36647_11_gram74_run32 := by decide +kernel

private def box36647_11_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram74_run32.bind (run row36647Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box36647_11_gram74_run40 : Option (Grid 11) := box36647_11_gram74_run40Rows.map Grid.ofRows
private theorem box36647_11_gram74_run40_eq : (box36647_11_gram74_run32.bind (run row36647Orientation.signs 2 0x80738072)) = box36647_11_gram74_run40 := by decide +kernel

private theorem box36647_11_gram74_run : box36647_11_gram72_right.bind (run row36647Orientation.signs 42 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a67495a4654265a1652165956486546154) = box36647_11_gram74_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a67495a4654265a1652165956486546154 box36647_11_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a6 box36647_11_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a9649864865472549154 box36647_11_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x80738072874274517021712082a6865472547154708382737492809290728742904185a6 box36647_11_gram74_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x80738072874274517021712082a6865472547154 box36647_11_gram74_run32_eq (box36647_11_gram74_run40_eq)))))

def box36647_11_gram74 : Tree 11 := .close 42 0x80738072874274517021712082a6865472547154708382737492809290728742904185a692a682a6a984a96498648654725491547083874240518041502185a682a681a67495a4654265a1652165956486546154
private theorem box36647_11_gram74_checked : box36647_11_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram74_run (by decide +kernel)

def box36647_11_gram72 : Tree 11 := .split 8 0x85a686544051502185a6216561544251 4 6 (-186899799350857) box36647_11_gram73 box36647_11_gram74
private theorem box36647_11_gram72_checked : box36647_11_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram72_run box36647_11_gram72_left_eq box36647_11_gram72_right_eq box36647_11_gram73_checked box36647_11_gram74_checked

private def box36647_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram71_right.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_11_gram75_run0 : Option (Grid 11) := box36647_11_gram75_run0Rows.map Grid.ofRows
private theorem box36647_11_gram75_run0_eq : (box36647_11_gram71_right.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_11_gram75_run0 := by decide +kernel

private theorem box36647_11_gram75_run : box36647_11_gram71_right.bind (run row36647Orientation.signs 2 0x42654251) = box36647_11_gram75_run0 :=
  box36647_11_gram75_run0_eq

private def box36647_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram75_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram75_left : Option (Grid 11) := box36647_11_gram75_leftRows.map Grid.ofRows
private theorem box36647_11_gram75_left_eq : splitChild? row36647Orientation.signs box36647_11_gram75_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram75_left := by decide +kernel

private def box36647_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram75_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram75_right : Option (Grid 11) := box36647_11_gram75_rightRows.map Grid.ofRows
private theorem box36647_11_gram75_right_eq : splitChild? row36647Orientation.signs box36647_11_gram75_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram75_right := by decide +kernel

private def box36647_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram75_left.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742804182a6865472548154749285a681a68194856486549254725491544051502185a642a67495a4652165869495646154))).map Grid.toRows)
private def box36647_11_gram76_run0 : Option (Grid 11) := box36647_11_gram76_run0Rows.map Grid.ofRows
private theorem box36647_11_gram76_run0_eq : (box36647_11_gram75_left.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742804182a6865472548154749285a681a68194856486549254725491544051502185a642a67495a4652165869495646154)) = box36647_11_gram76_run0 := by decide +kernel

private def box36647_11_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram76_run0.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742804182a6865472548154749285a681a681948564865492547254915440515021))).map Grid.toRows)
private def box36647_11_gram76_run8 : Option (Grid 11) := box36647_11_gram76_run8Rows.map Grid.ofRows
private theorem box36647_11_gram76_run8_eq : (box36647_11_gram76_run0.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742804182a6865472548154749285a681a681948564865492547254915440515021)) = box36647_11_gram76_run8 := by decide +kernel

private def box36647_11_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram76_run8.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742804182a6865472548154749285a681a6))).map Grid.toRows)
private def box36647_11_gram76_run16 : Option (Grid 11) := box36647_11_gram76_run16Rows.map Grid.ofRows
private theorem box36647_11_gram76_run16_eq : (box36647_11_gram76_run8.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742804182a6865472548154749285a681a6)) = box36647_11_gram76_run16 := by decide +kernel

private def box36647_11_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram76_run16.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742))).map Grid.toRows)
private def box36647_11_gram76_run24 : Option (Grid 11) := box36647_11_gram76_run24Rows.map Grid.ofRows
private theorem box36647_11_gram76_run24_eq : (box36647_11_gram76_run16.bind (run row36647Orientation.signs 8 0x702121707120721072547154708374928742)) = box36647_11_gram76_run24 := by decide +kernel

private def box36647_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram76_run24.bind (run row36647Orientation.signs 1 0x7021))).map Grid.toRows)
private def box36647_11_gram76_run32 : Option (Grid 11) := box36647_11_gram76_run32Rows.map Grid.ofRows
private theorem box36647_11_gram76_run32_eq : (box36647_11_gram76_run24.bind (run row36647Orientation.signs 1 0x7021)) = box36647_11_gram76_run32 := by decide +kernel

private theorem box36647_11_gram76_run : box36647_11_gram75_left.bind (run row36647Orientation.signs 33 0x702121707120721072547154708374928742804182a6865472548154749285a681a68194856486549254725491544051502185a642a67495a4652165869495646154) = box36647_11_gram76_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x702121707120721072547154708374928742804182a6865472548154749285a681a68194856486549254725491544051502185a642a67495a4652165869495646154 box36647_11_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x702121707120721072547154708374928742804182a6865472548154749285a681a681948564865492547254915440515021 box36647_11_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x702121707120721072547154708374928742804182a6865472548154749285a681a6 box36647_11_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x702121707120721072547154708374928742 box36647_11_gram76_run24_eq (box36647_11_gram76_run32_eq))))

def box36647_11_gram76 : Tree 11 := .close 33 0x702121707120721072547154708374928742804182a6865472548154749285a681a68194856486549254725491544051502185a642a67495a4652165869495646154
private theorem box36647_11_gram76_checked : box36647_11_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram76_run (by decide +kernel)

private def box36647_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram75_right.bind (run row36647Orientation.signs 8 0x721071547083749287428041925472544051502182a681a674954265a165216595646154))).map Grid.toRows)
private def box36647_11_gram77_run0 : Option (Grid 11) := box36647_11_gram77_run0Rows.map Grid.ofRows
private theorem box36647_11_gram77_run0_eq : (box36647_11_gram75_right.bind (run row36647Orientation.signs 8 0x721071547083749287428041925472544051502182a681a674954265a165216595646154)) = box36647_11_gram77_run0 := by decide +kernel

private def box36647_11_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram77_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874280419254725440515021))).map Grid.toRows)
private def box36647_11_gram77_run8 : Option (Grid 11) := box36647_11_gram77_run8Rows.map Grid.ofRows
private theorem box36647_11_gram77_run8_eq : (box36647_11_gram77_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874280419254725440515021)) = box36647_11_gram77_run8 := by decide +kernel

private def box36647_11_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram77_run8.bind (run row36647Orientation.signs 2 0x72107154))).map Grid.toRows)
private def box36647_11_gram77_run16 : Option (Grid 11) := box36647_11_gram77_run16Rows.map Grid.ofRows
private theorem box36647_11_gram77_run16_eq : (box36647_11_gram77_run8.bind (run row36647Orientation.signs 2 0x72107154)) = box36647_11_gram77_run16 := by decide +kernel

private theorem box36647_11_gram77_run : box36647_11_gram75_right.bind (run row36647Orientation.signs 18 0x721071547083749287428041925472544051502182a681a674954265a165216595646154) = box36647_11_gram77_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x721071547083749287428041925472544051502182a681a674954265a165216595646154 box36647_11_gram77_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7210715470837492874280419254725440515021 box36647_11_gram77_run8_eq (box36647_11_gram77_run16_eq))

def box36647_11_gram77 : Tree 11 := .close 18 0x721071547083749287428041925472544051502182a681a674954265a165216595646154
private theorem box36647_11_gram77_checked : box36647_11_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram77_run (by decide +kernel)

def box36647_11_gram75 : Tree 11 := .split 2 0x42654251 4 6 (-186899799350857) box36647_11_gram76 box36647_11_gram77
private theorem box36647_11_gram75_checked : box36647_11_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram75_run box36647_11_gram75_left_eq box36647_11_gram75_right_eq box36647_11_gram76_checked box36647_11_gram77_checked

def box36647_11_gram71 : Tree 11 := .split 7 0x312086a4a465a265216561546152 4 5 (37184014893587) box36647_11_gram72 box36647_11_gram75
private theorem box36647_11_gram71_checked : box36647_11_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram71_run box36647_11_gram71_left_eq box36647_11_gram71_right_eq box36647_11_gram72_checked box36647_11_gram75_checked

private def box36647_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram70_right.bind (run row36647Orientation.signs 6 0x86a4312043a8a465a2656152))).map Grid.toRows)
private def box36647_11_gram78_run0 : Option (Grid 11) := box36647_11_gram78_run0Rows.map Grid.ofRows
private theorem box36647_11_gram78_run0_eq : (box36647_11_gram70_right.bind (run row36647Orientation.signs 6 0x86a4312043a8a465a2656152)) = box36647_11_gram78_run0 := by decide +kernel

private theorem box36647_11_gram78_run : box36647_11_gram70_right.bind (run row36647Orientation.signs 6 0x86a4312043a8a465a2656152) = box36647_11_gram78_run0 :=
  box36647_11_gram78_run0_eq

private def box36647_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram78_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram78_left : Option (Grid 11) := box36647_11_gram78_leftRows.map Grid.ofRows
private theorem box36647_11_gram78_left_eq : splitChild? row36647Orientation.signs box36647_11_gram78_run0 0 0 4 5 (37184014893587) false = box36647_11_gram78_left := by decide +kernel

private def box36647_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram78_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram78_right : Option (Grid 11) := box36647_11_gram78_rightRows.map Grid.ofRows
private theorem box36647_11_gram78_right_eq : splitChild? row36647Orientation.signs box36647_11_gram78_run0 0 0 4 5 (37184014893587) true = box36647_11_gram78_right := by decide +kernel

private def box36647_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram78_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865492544051502185a6426521659564915461544251))).map Grid.toRows)
private def box36647_11_gram79_run0 : Option (Grid 11) := box36647_11_gram79_run0Rows.map Grid.ofRows
private theorem box36647_11_gram79_run0_eq : (box36647_11_gram78_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865492544051502185a6426521659564915461544251)) = box36647_11_gram79_run0 := by decide +kernel

private def box36647_11_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram79_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865492544051))).map Grid.toRows)
private def box36647_11_gram79_run8 : Option (Grid 11) := box36647_11_gram79_run8Rows.map Grid.ofRows
private theorem box36647_11_gram79_run8_eq : (box36647_11_gram79_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865492544051)) = box36647_11_gram79_run8 := by decide +kernel

private def box36647_11_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram79_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_11_gram79_run16 : Option (Grid 11) := box36647_11_gram79_run16Rows.map Grid.ofRows
private theorem box36647_11_gram79_run16_eq : (box36647_11_gram79_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_11_gram79_run16 := by decide +kernel

private theorem box36647_11_gram79_run : box36647_11_gram78_left.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865492544051502185a6426521659564915461544251) = box36647_11_gram79_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865492544051502185a6426521659564915461544251 box36647_11_gram79_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865492544051 box36647_11_gram79_run8_eq (box36647_11_gram79_run16_eq))

private def box36647_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram79_run16 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram79_left : Option (Grid 11) := box36647_11_gram79_leftRows.map Grid.ofRows
private theorem box36647_11_gram79_left_eq : splitChild? row36647Orientation.signs box36647_11_gram79_run16 0 0 4 6 (-186899799350857) false = box36647_11_gram79_left := by decide +kernel

private def box36647_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram79_run16 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram79_right : Option (Grid 11) := box36647_11_gram79_rightRows.map Grid.ofRows
private theorem box36647_11_gram79_right_eq : splitChild? row36647Orientation.signs box36647_11_gram79_run16 0 0 4 6 (-186899799350857) true = box36647_11_gram79_right := by decide +kernel

private def box36647_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram79_left.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a67495a165216586949864956486546154))).map Grid.toRows)
private def box36647_11_gram80_run0 : Option (Grid 11) := box36647_11_gram80_run0Rows.map Grid.ofRows
private theorem box36647_11_gram80_run0_eq : (box36647_11_gram79_left.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a67495a165216586949864956486546154)) = box36647_11_gram80_run0 := by decide +kernel

private def box36647_11_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run0.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a6))).map Grid.toRows)
private def box36647_11_gram80_run8 : Option (Grid 11) := box36647_11_gram80_run8Rows.map Grid.ofRows
private theorem box36647_11_gram80_run8_eq : (box36647_11_gram80_run0.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a6)) = box36647_11_gram80_run8 := by decide +kernel

private def box36647_11_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run8.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382))).map Grid.toRows)
private def box36647_11_gram80_run16 : Option (Grid 11) := box36647_11_gram80_run16Rows.map Grid.ofRows
private theorem box36647_11_gram80_run16_eq : (box36647_11_gram80_run8.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382)) = box36647_11_gram80_run16 := by decide +kernel

private def box36647_11_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run16.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a68194))).map Grid.toRows)
private def box36647_11_gram80_run24 : Option (Grid 11) := box36647_11_gram80_run24Rows.map Grid.ofRows
private theorem box36647_11_gram80_run24_eq : (box36647_11_gram80_run16.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a68194)) = box36647_11_gram80_run24 := by decide +kernel

private def box36647_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run24.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a486438521658065619491848754865472548154708374929382))).map Grid.toRows)
private def box36647_11_gram80_run32 : Option (Grid 11) := box36647_11_gram80_run32Rows.map Grid.ofRows
private theorem box36647_11_gram80_run32_eq : (box36647_11_gram80_run24.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a486438521658065619491848754865472548154708374929382)) = box36647_11_gram80_run32 := by decide +kernel

private def box36647_11_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run32.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194))).map Grid.toRows)
private def box36647_11_gram80_run40 : Option (Grid 11) := box36647_11_gram80_run40Rows.map Grid.ofRows
private theorem box36647_11_gram80_run40_eq : (box36647_11_gram80_run32.bind (run row36647Orientation.signs 8 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194)) = box36647_11_gram80_run40 := by decide +kernel

private def box36647_11_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run40.bind (run row36647Orientation.signs 8 0x90859075957498648654708350838753745380537492437290725342804150213270872082105397))).map Grid.toRows)
private def box36647_11_gram80_run48 : Option (Grid 11) := box36647_11_gram80_run48Rows.map Grid.ofRows
private theorem box36647_11_gram80_run48_eq : (box36647_11_gram80_run40.bind (run row36647Orientation.signs 8 0x90859075957498648654708350838753745380537492437290725342804150213270872082105397)) = box36647_11_gram80_run48 := by decide +kernel

private def box36647_11_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run48.bind (run row36647Orientation.signs 8 0x908590759574986486547083508387537453805374924372))).map Grid.toRows)
private def box36647_11_gram80_run56 : Option (Grid 11) := box36647_11_gram80_run56Rows.map Grid.ofRows
private theorem box36647_11_gram80_run56_eq : (box36647_11_gram80_run48.bind (run row36647Orientation.signs 8 0x908590759574986486547083508387537453805374924372)) = box36647_11_gram80_run56 := by decide +kernel

private def box36647_11_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram80_run56.bind (run row36647Orientation.signs 4 0x9085907595749864))).map Grid.toRows)
private def box36647_11_gram80_run64 : Option (Grid 11) := box36647_11_gram80_run64Rows.map Grid.ofRows
private theorem box36647_11_gram80_run64_eq : (box36647_11_gram80_run56.bind (run row36647Orientation.signs 4 0x9085907595749864)) = box36647_11_gram80_run64 := by decide +kernel

private theorem box36647_11_gram80_run : box36647_11_gram79_left.bind (run row36647Orientation.signs 68 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a67495a165216586949864956486546154) = box36647_11_gram80_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a67495a165216586949864956486546154 box36647_11_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a6 box36647_11_gram80_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382 box36647_11_gram80_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a68194 box36647_11_gram80_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a486438521658065619491848754865472548154708374929382 box36647_11_gram80_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194 box36647_11_gram80_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x90859075957498648654708350838753745380537492437290725342804150213270872082105397 box36647_11_gram80_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x908590759574986486547083508387537453805374924372 box36647_11_gram80_run56_eq (box36647_11_gram80_run64_eq))))))))

def box36647_11_gram80 : Tree 11 := .close 68 0x9085907595749864865470835083875374538053749243729072534280415021327087208210539785a682a642a6a4864385216580656194918487548654725481547083749293826052874250619041539785a682a6819498648564865492547254915480549382605240518041502185a682a642a681a67495a165216586949864956486546154
private theorem box36647_11_gram80_checked : box36647_11_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram80_run (by decide +kernel)

private def box36647_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram79_right.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265a1652165819495648564916486546154))).map Grid.toRows)
private def box36647_11_gram81_run0 : Option (Grid 11) := box36647_11_gram81_run0Rows.map Grid.ofRows
private theorem box36647_11_gram81_run0_eq : (box36647_11_gram79_right.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265a1652165819495648564916486546154)) = box36647_11_gram81_run0 := by decide +kernel

private def box36647_11_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram81_run0.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265))).map Grid.toRows)
private def box36647_11_gram81_run8 : Option (Grid 11) := box36647_11_gram81_run8Rows.map Grid.ofRows
private theorem box36647_11_gram81_run8_eq : (box36647_11_gram81_run0.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265)) = box36647_11_gram81_run8 := by decide +kernel

private def box36647_11_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram81_run8.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243723270821085a682a6865492547254805470838742))).map Grid.toRows)
private def box36647_11_gram81_run16 : Option (Grid 11) := box36647_11_gram81_run16Rows.map Grid.ofRows
private theorem box36647_11_gram81_run16_eq : (box36647_11_gram81_run8.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243723270821085a682a6865492547254805470838742)) = box36647_11_gram81_run16 := by decide +kernel

private def box36647_11_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram81_run16.bind (run row36647Orientation.signs 8 0x3210318432747254815474924382437232708210))).map Grid.toRows)
private def box36647_11_gram81_run24 : Option (Grid 11) := box36647_11_gram81_run24Rows.map Grid.ofRows
private theorem box36647_11_gram81_run24_eq : (box36647_11_gram81_run16.bind (run row36647Orientation.signs 8 0x3210318432747254815474924382437232708210)) = box36647_11_gram81_run24 := by decide +kernel

private def box36647_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram81_run24.bind (run row36647Orientation.signs 2 0x32103184))).map Grid.toRows)
private def box36647_11_gram81_run32 : Option (Grid 11) := box36647_11_gram81_run32Rows.map Grid.ofRows
private theorem box36647_11_gram81_run32_eq : (box36647_11_gram81_run24.bind (run row36647Orientation.signs 2 0x32103184)) = box36647_11_gram81_run32 := by decide +kernel

private theorem box36647_11_gram81_run : box36647_11_gram79_right.bind (run row36647Orientation.signs 34 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265a1652165819495648564916486546154) = box36647_11_gram81_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265a1652165819495648564916486546154 box36647_11_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265 box36647_11_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x321031843274725481547492438243723270821085a682a6865492547254805470838742 box36647_11_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x3210318432747254815474924382437232708210 box36647_11_gram81_run24_eq (box36647_11_gram81_run32_eq))))

def box36647_11_gram81 : Tree 11 := .close 34 0x321031843274725481547492438243723270821085a682a686549254725480547083874240518041502185a682a681a674954265a1652165819495648564916486546154
private theorem box36647_11_gram81_checked : box36647_11_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram81_run (by decide +kernel)

def box36647_11_gram79 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865492544051502185a6426521659564915461544251 4 6 (-186899799350857) box36647_11_gram80 box36647_11_gram81
private theorem box36647_11_gram79_checked : box36647_11_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram79_run box36647_11_gram79_left_eq box36647_11_gram79_right_eq box36647_11_gram80_checked box36647_11_gram81_checked

private def box36647_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram78_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865491544051502185a642652165956461544251))).map Grid.toRows)
private def box36647_11_gram82_run0 : Option (Grid 11) := box36647_11_gram82_run0Rows.map Grid.ofRows
private theorem box36647_11_gram82_run0_eq : (box36647_11_gram78_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865491544051502185a642652165956461544251)) = box36647_11_gram82_run0 := by decide +kernel

private def box36647_11_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram82_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686549154))).map Grid.toRows)
private def box36647_11_gram82_run8 : Option (Grid 11) := box36647_11_gram82_run8Rows.map Grid.ofRows
private theorem box36647_11_gram82_run8_eq : (box36647_11_gram82_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686549154)) = box36647_11_gram82_run8 := by decide +kernel

private theorem box36647_11_gram82_run : box36647_11_gram78_right.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865491544051502185a642652165956461544251) = box36647_11_gram82_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865491544051502185a642652165956461544251 box36647_11_gram82_run0_eq (box36647_11_gram82_run8_eq)

private def box36647_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram82_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram82_left : Option (Grid 11) := box36647_11_gram82_leftRows.map Grid.ofRows
private theorem box36647_11_gram82_left_eq : splitChild? row36647Orientation.signs box36647_11_gram82_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram82_left := by decide +kernel

private def box36647_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram82_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram82_right : Option (Grid 11) := box36647_11_gram82_rightRows.map Grid.ofRows
private theorem box36647_11_gram82_right_eq : splitChild? row36647Orientation.signs box36647_11_gram82_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram82_right := by decide +kernel

private def box36647_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram82_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a681a67495a16521658694956486546154))).map Grid.toRows)
private def box36647_11_gram83_run0 : Option (Grid 11) := box36647_11_gram83_run0Rows.map Grid.ofRows
private theorem box36647_11_gram83_run0_eq : (box36647_11_gram82_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a681a67495a16521658694956486546154)) = box36647_11_gram83_run0 := by decide +kernel

private def box36647_11_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a6))).map Grid.toRows)
private def box36647_11_gram83_run8 : Option (Grid 11) := box36647_11_gram83_run8Rows.map Grid.ofRows
private theorem box36647_11_gram83_run8_eq : (box36647_11_gram83_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a6)) = box36647_11_gram83_run8 := by decide +kernel

private def box36647_11_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564))).map Grid.toRows)
private def box36647_11_gram83_run16 : Option (Grid 11) := box36647_11_gram83_run16Rows.map Grid.ofRows
private theorem box36647_11_gram83_run16_eq : (box36647_11_gram83_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564)) = box36647_11_gram83_run16 := by decide +kernel

private def box36647_11_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654))).map Grid.toRows)
private def box36647_11_gram83_run24 : Option (Grid 11) := box36647_11_gram83_run24Rows.map Grid.ofRows
private theorem box36647_11_gram83_run24_eq : (box36647_11_gram83_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654)) = box36647_11_gram83_run24 := by decide +kernel

private def box36647_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072))).map Grid.toRows)
private def box36647_11_gram83_run32 : Option (Grid 11) := box36647_11_gram83_run32Rows.map Grid.ofRows
private theorem box36647_11_gram83_run32_eq : (box36647_11_gram83_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072)) = box36647_11_gram83_run32 := by decide +kernel

private def box36647_11_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run32.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a6))).map Grid.toRows)
private def box36647_11_gram83_run40 : Option (Grid 11) := box36647_11_gram83_run40Rows.map Grid.ofRows
private theorem box36647_11_gram83_run40_eq : (box36647_11_gram83_run32.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a6)) = box36647_11_gram83_run40 := by decide +kernel

private def box36647_11_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run40.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654))).map Grid.toRows)
private def box36647_11_gram83_run48 : Option (Grid 11) := box36647_11_gram83_run48Rows.map Grid.ofRows
private theorem box36647_11_gram83_run48_eq : (box36647_11_gram83_run40.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654)) = box36647_11_gram83_run48 := by decide +kernel

private def box36647_11_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run48.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a76174513270712031205397))).map Grid.toRows)
private def box36647_11_gram83_run56 : Option (Grid 11) := box36647_11_gram83_run56Rows.map Grid.ofRows
private theorem box36647_11_gram83_run56_eq : (box36647_11_gram83_run48.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a765716576949184957476545342a76174513270712031205397)) = box36647_11_gram83_run56 := by decide +kernel

private def box36647_11_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run56.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a7657165769491849574))).map Grid.toRows)
private def box36647_11_gram83_run64 : Option (Grid 11) := box36647_11_gram83_run64Rows.map Grid.ofRows
private theorem box36647_11_gram83_run64_eq : (box36647_11_gram83_run56.bind (run row36647Orientation.signs 8 0x321032973197927672a5938593759175a7657165769491849574)) = box36647_11_gram83_run64 := by decide +kernel

private def box36647_11_gram83_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram83_run64.bind (run row36647Orientation.signs 5 0x321032973197927672a5))).map Grid.toRows)
private def box36647_11_gram83_run72 : Option (Grid 11) := box36647_11_gram83_run72Rows.map Grid.ofRows
private theorem box36647_11_gram83_run72_eq : (box36647_11_gram83_run64.bind (run row36647Orientation.signs 5 0x321032973197927672a5)) = box36647_11_gram83_run72 := by decide +kernel

private theorem box36647_11_gram83_run : box36647_11_gram82_left.bind (run row36647Orientation.signs 77 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a681a67495a16521658694956486546154) = box36647_11_gram83_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a681a67495a16521658694956486546154 box36647_11_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a6 box36647_11_gram83_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564 box36647_11_gram83_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654 box36647_11_gram83_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072 box36647_11_gram83_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a6 box36647_11_gram83_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654 box36647_11_gram83_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x321032973197927672a5938593759175a765716576949184957476545342a76174513270712031205397 box36647_11_gram83_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x321032973197927672a5938593759175a7657165769491849574 box36647_11_gram83_run64_eq (box36647_11_gram83_run72_eq)))))))))

def box36647_11_gram83 : Tree 11 := .close 77 0x321032973197927672a5938593759175a765716576949184957476545342a7617451327071203120539785a67496938543857694986486547654725470838742745180417120539785a682a68654725481547154708393824072874274518041712085a682a698648654815470838742804185a682a681948564865492547254915481544051502185a681a67495a16521658694956486546154
private theorem box36647_11_gram83_checked : box36647_11_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram83_run (by decide +kernel)

private def box36647_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram82_right.bind (run row36647Orientation.signs 8 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a621a674954265a1658194956491646154))).map Grid.toRows)
private def box36647_11_gram84_run0 : Option (Grid 11) := box36647_11_gram84_run0Rows.map Grid.ofRows
private theorem box36647_11_gram84_run0_eq : (box36647_11_gram82_right.bind (run row36647Orientation.signs 8 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a621a674954265a1658194956491646154)) = box36647_11_gram84_run0 := by decide +kernel

private def box36647_11_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram84_run0.bind (run row36647Orientation.signs 8 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a6))).map Grid.toRows)
private def box36647_11_gram84_run8 : Option (Grid 11) := box36647_11_gram84_run8Rows.map Grid.ofRows
private theorem box36647_11_gram84_run8_eq : (box36647_11_gram84_run0.bind (run row36647Orientation.signs 8 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a6)) = box36647_11_gram84_run8 := by decide +kernel

private def box36647_11_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram84_run8.bind (run row36647Orientation.signs 8 0x5210509770839072874274519041804171208210925472549154))).map Grid.toRows)
private def box36647_11_gram84_run16 : Option (Grid 11) := box36647_11_gram84_run16Rows.map Grid.ofRows
private theorem box36647_11_gram84_run16_eq : (box36647_11_gram84_run8.bind (run row36647Orientation.signs 8 0x5210509770839072874274519041804171208210925472549154)) = box36647_11_gram84_run16 := by decide +kernel

private def box36647_11_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram84_run16.bind (run row36647Orientation.signs 5 0x52105097708390728742))).map Grid.toRows)
private def box36647_11_gram84_run24 : Option (Grid 11) := box36647_11_gram84_run24Rows.map Grid.ofRows
private theorem box36647_11_gram84_run24_eq : (box36647_11_gram84_run16.bind (run row36647Orientation.signs 5 0x52105097708390728742)) = box36647_11_gram84_run24 := by decide +kernel

private theorem box36647_11_gram84_run : box36647_11_gram82_right.bind (run row36647Orientation.signs 29 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a621a674954265a1658194956491646154) = box36647_11_gram84_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a621a674954265a1658194956491646154 box36647_11_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a6 box36647_11_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5210509770839072874274519041804171208210925472549154 box36647_11_gram84_run16_eq (box36647_11_gram84_run24_eq)))

def box36647_11_gram84 : Tree 11 := .close 29 0x521050977083907287427451904180417120821092547254915480547083874240518041502182a681a621a674954265a1658194956491646154
private theorem box36647_11_gram84_checked : box36647_11_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram84_run (by decide +kernel)

def box36647_11_gram82 : Tree 11 := .split 15 0x85a6865485a6865485a6865491544051502185a642652165956461544251 4 6 (-186899799350857) box36647_11_gram83 box36647_11_gram84
private theorem box36647_11_gram82_checked : box36647_11_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram78_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram82_run box36647_11_gram82_left_eq box36647_11_gram82_right_eq box36647_11_gram83_checked box36647_11_gram84_checked

def box36647_11_gram78 : Tree 11 := .split 6 0x86a4312043a8a465a2656152 4 5 (37184014893587) box36647_11_gram79 box36647_11_gram82
private theorem box36647_11_gram78_checked : box36647_11_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram78_run box36647_11_gram78_left_eq box36647_11_gram78_right_eq box36647_11_gram79_checked box36647_11_gram82_checked

def box36647_11_gram70 : Tree 11 := .split 3 0x2165a4968694 5 6 (87089276379343) box36647_11_gram71 box36647_11_gram78
private theorem box36647_11_gram70_checked : box36647_11_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram70_run box36647_11_gram70_left_eq box36647_11_gram70_right_eq box36647_11_gram71_checked box36647_11_gram78_checked

private def box36647_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram69_right.bind (run row36647Orientation.signs 6 0x9154a4524265216561949564))).map Grid.toRows)
private def box36647_11_gram85_run0 : Option (Grid 11) := box36647_11_gram85_run0Rows.map Grid.ofRows
private theorem box36647_11_gram85_run0_eq : (box36647_11_gram69_right.bind (run row36647Orientation.signs 6 0x9154a4524265216561949564)) = box36647_11_gram85_run0 := by decide +kernel

private theorem box36647_11_gram85_run : box36647_11_gram69_right.bind (run row36647Orientation.signs 6 0x9154a4524265216561949564) = box36647_11_gram85_run0 :=
  box36647_11_gram85_run0_eq

private def box36647_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram85_run0 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram85_left : Option (Grid 11) := box36647_11_gram85_leftRows.map Grid.ofRows
private theorem box36647_11_gram85_left_eq : splitChild? row36647Orientation.signs box36647_11_gram85_run0 0 0 5 6 (87089276379343) false = box36647_11_gram85_left := by decide +kernel

private def box36647_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram85_run0 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram85_right : Option (Grid 11) := box36647_11_gram85_rightRows.map Grid.ofRows
private theorem box36647_11_gram85_right_eq : splitChild? row36647Orientation.signs box36647_11_gram85_run0 0 0 5 6 (87089276379343) true = box36647_11_gram85_right := by decide +kernel

private def box36647_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram85_left.bind (run row36647Orientation.signs 6 0x9254a2654265956491646152))).map Grid.toRows)
private def box36647_11_gram86_run0 : Option (Grid 11) := box36647_11_gram86_run0Rows.map Grid.ofRows
private theorem box36647_11_gram86_run0_eq : (box36647_11_gram85_left.bind (run row36647Orientation.signs 6 0x9254a2654265956491646152)) = box36647_11_gram86_run0 := by decide +kernel

private theorem box36647_11_gram86_run : box36647_11_gram85_left.bind (run row36647Orientation.signs 6 0x9254a2654265956491646152) = box36647_11_gram86_run0 :=
  box36647_11_gram86_run0_eq

private def box36647_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram86_run0 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram86_left : Option (Grid 11) := box36647_11_gram86_leftRows.map Grid.ofRows
private theorem box36647_11_gram86_left_eq : splitChild? row36647Orientation.signs box36647_11_gram86_run0 0 0 4 5 (37184014893587) false = box36647_11_gram86_left := by decide +kernel

private def box36647_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram86_run0 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram86_right : Option (Grid 11) := box36647_11_gram86_rightRows.map Grid.ofRows
private theorem box36647_11_gram86_right_eq : splitChild? row36647Orientation.signs box36647_11_gram86_run0 0 0 4 5 (37184014893587) true = box36647_11_gram86_right := by decide +kernel

private def box36647_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram86_left.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a4869481949864956491649254725461547492a45264524251))).map Grid.toRows)
private def box36647_11_gram87_run0 : Option (Grid 11) := box36647_11_gram87_run0Rows.map Grid.ofRows
private theorem box36647_11_gram87_run0_eq : (box36647_11_gram86_left.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a4869481949864956491649254725461547492a45264524251)) = box36647_11_gram87_run0 := by decide +kernel

private def box36647_11_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run0.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a48694819498649564))).map Grid.toRows)
private def box36647_11_gram87_run8 : Option (Grid 11) := box36647_11_gram87_run8Rows.map Grid.ofRows
private theorem box36647_11_gram87_run8_eq : (box36647_11_gram87_run0.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a48694819498649564)) = box36647_11_gram87_run8 := by decide +kernel

private def box36647_11_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run8.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a6))).map Grid.toRows)
private def box36647_11_gram87_run16 : Option (Grid 11) := box36647_11_gram87_run16Rows.map Grid.ofRows
private theorem box36647_11_gram87_run16_eq : (box36647_11_gram87_run8.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a6)) = box36647_11_gram87_run16 := by decide +kernel

private def box36647_11_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run16.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a9649864956485649164925472546154))).map Grid.toRows)
private def box36647_11_gram87_run24 : Option (Grid 11) := box36647_11_gram87_run24Rows.map Grid.ofRows
private theorem box36647_11_gram87_run24_eq : (box36647_11_gram87_run16.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a9649864956485649164925472546154)) = box36647_11_gram87_run24 := by decide +kernel

private def box36647_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run24.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984))).map Grid.toRows)
private def box36647_11_gram87_run32 : Option (Grid 11) := box36647_11_gram87_run32Rows.map Grid.ofRows
private theorem box36647_11_gram87_run32_eq : (box36647_11_gram87_run24.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984)) = box36647_11_gram87_run32 := by decide +kernel

private def box36647_11_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run32.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061))).map Grid.toRows)
private def box36647_11_gram87_run40 : Option (Grid 11) := box36647_11_gram87_run40Rows.map Grid.ofRows
private theorem box36647_11_gram87_run40_eq : (box36647_11_gram87_run32.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061)) = box36647_11_gram87_run40 := by decide +kernel

private def box36647_11_gram87_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run40.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054))).map Grid.toRows)
private def box36647_11_gram87_run48 : Option (Grid 11) := box36647_11_gram87_run48Rows.map Grid.ofRows
private theorem box36647_11_gram87_run48_eq : (box36647_11_gram87_run40.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054)) = box36647_11_gram87_run48 := by decide +kernel

private def box36647_11_gram87_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run48.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a9))).map Grid.toRows)
private def box36647_11_gram87_run56 : Option (Grid 11) := box36647_11_gram87_run56Rows.map Grid.ofRows
private theorem box36647_11_gram87_run56_eq : (box36647_11_gram87_run48.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084827380734372984287427021327082a9)) = box36647_11_gram87_run56 := by decide +kernel

private def box36647_11_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram87_run56.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084))).map Grid.toRows)
private def box36647_11_gram87_run64 : Option (Grid 11) := box36647_11_gram87_run64Rows.map Grid.ofRows
private theorem box36647_11_gram87_run64_eq : (box36647_11_gram87_run56.bind (run row36647Orientation.signs 8 0x81308120312082a980a992863284a084)) = box36647_11_gram87_run64 := by decide +kernel

private theorem box36647_11_gram87_run : box36647_11_gram86_left.bind (run row36647Orientation.signs 72 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a4869481949864956491649254725461547492a45264524251) = box36647_11_gram87_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a4869481949864956491649254725461547492a45264524251 box36647_11_gram87_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a48694819498649564 box36647_11_gram87_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a6 box36647_11_gram87_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a9649864956485649164925472546154 box36647_11_gram87_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984 box36647_11_gram87_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061 box36647_11_gram87_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054 box36647_11_gram87_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x81308120312082a980a992863284a084827380734372984287427021327082a9 box36647_11_gram87_run56_eq (box36647_11_gram87_run64_eq))))))))

def box36647_11_gram87 : Tree 11 := .close 72 0x81308120312082a980a992863284a084827380734372984287427021327082a980a943a8806598649254725471547054708382737492a062a052874286a15061904182a982a62165806586948194a984a96498649564856491649254725461547492a4526452605286a14051502185a64265a165216586a4869481949864956491649254725461547492a45264524251
private theorem box36647_11_gram87_checked : box36647_11_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram87_run (by decide +kernel)

private def box36647_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram86_right.bind (run row36647Orientation.signs 8 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492a4625462a45264526152425195416541))).map Grid.toRows)
private def box36647_11_gram88_run0 : Option (Grid 11) := box36647_11_gram88_run0Rows.map Grid.ofRows
private theorem box36647_11_gram88_run0_eq : (box36647_11_gram86_right.bind (run row36647Orientation.signs 8 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492a4625462a45264526152425195416541)) = box36647_11_gram88_run0 := by decide +kernel

private def box36647_11_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram88_run0.bind (run row36647Orientation.signs 8 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492))).map Grid.toRows)
private def box36647_11_gram88_run8 : Option (Grid 11) := box36647_11_gram88_run8Rows.map Grid.ofRows
private theorem box36647_11_gram88_run8_eq : (box36647_11_gram88_run0.bind (run row36647Orientation.signs 8 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492)) = box36647_11_gram88_run8 := by decide +kernel

private def box36647_11_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram88_run8.bind (run row36647Orientation.signs 8 0x807387928092984290427042425190514051502182a67495216586a4))).map Grid.toRows)
private def box36647_11_gram88_run16 : Option (Grid 11) := box36647_11_gram88_run16Rows.map Grid.ofRows
private theorem box36647_11_gram88_run16_eq : (box36647_11_gram88_run8.bind (run row36647Orientation.signs 8 0x807387928092984290427042425190514051502182a67495216586a4)) = box36647_11_gram88_run16 := by decide +kernel

private def box36647_11_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram88_run16.bind (run row36647Orientation.signs 6 0x807387928092984290427042))).map Grid.toRows)
private def box36647_11_gram88_run24 : Option (Grid 11) := box36647_11_gram88_run24Rows.map Grid.ofRows
private theorem box36647_11_gram88_run24_eq : (box36647_11_gram88_run16.bind (run row36647Orientation.signs 6 0x807387928092984290427042)) = box36647_11_gram88_run24 := by decide +kernel

private theorem box36647_11_gram88_run : box36647_11_gram86_right.bind (run row36647Orientation.signs 30 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492a4625462a45264526152425195416541) = box36647_11_gram88_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492a4625462a45264526152425195416541 box36647_11_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492 box36647_11_gram88_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x807387928092984290427042425190514051502182a67495216586a4 box36647_11_gram88_run16_eq (box36647_11_gram88_run24_eq)))

def box36647_11_gram88 : Tree 11 := .close 30 0x807387928092984290427042425190514051502182a67495216586a486949564926491649254725461547492a4625462a45264526152425195416541
private theorem box36647_11_gram88_checked : box36647_11_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram88_run (by decide +kernel)

def box36647_11_gram86 : Tree 11 := .split 6 0x9254a2654265956491646152 4 5 (37184014893587) box36647_11_gram87 box36647_11_gram88
private theorem box36647_11_gram86_checked : box36647_11_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram86_run box36647_11_gram86_left_eq box36647_11_gram86_right_eq box36647_11_gram87_checked box36647_11_gram88_checked

private def box36647_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram85_right.bind (run row36647Orientation.signs 8 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a2654265a16586a481949864916461546152))).map Grid.toRows)
private def box36647_11_gram89_run0 : Option (Grid 11) := box36647_11_gram89_run0Rows.map Grid.ofRows
private theorem box36647_11_gram89_run0_eq : (box36647_11_gram85_right.bind (run row36647Orientation.signs 8 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a2654265a16586a481949864916461546152)) = box36647_11_gram89_run0 := by decide +kernel

private def box36647_11_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram89_run0.bind (run row36647Orientation.signs 8 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a265))).map Grid.toRows)
private def box36647_11_gram89_run8 : Option (Grid 11) := box36647_11_gram89_run8Rows.map Grid.ofRows
private theorem box36647_11_gram89_run8_eq : (box36647_11_gram89_run0.bind (run row36647Orientation.signs 8 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a265)) = box36647_11_gram89_run8 := by decide +kernel

private def box36647_11_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram89_run8.bind (run row36647Orientation.signs 8 0x8061605286a1506181a680658694819485649164))).map Grid.toRows)
private def box36647_11_gram89_run16 : Option (Grid 11) := box36647_11_gram89_run16Rows.map Grid.ofRows
private theorem box36647_11_gram89_run16_eq : (box36647_11_gram89_run8.bind (run row36647Orientation.signs 8 0x8061605286a1506181a680658694819485649164)) = box36647_11_gram89_run16 := by decide +kernel

private def box36647_11_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram89_run16.bind (run row36647Orientation.signs 2 0x80616052))).map Grid.toRows)
private def box36647_11_gram89_run24 : Option (Grid 11) := box36647_11_gram89_run24Rows.map Grid.ofRows
private theorem box36647_11_gram89_run24_eq : (box36647_11_gram89_run16.bind (run row36647Orientation.signs 2 0x80616052)) = box36647_11_gram89_run24 := by decide +kernel

private theorem box36647_11_gram89_run : box36647_11_gram85_right.bind (run row36647Orientation.signs 26 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a2654265a16586a481949864916461546152) = box36647_11_gram89_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a2654265a16586a481949864916461546152 box36647_11_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a265 box36647_11_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8061605286a1506181a680658694819485649164 box36647_11_gram89_run16_eq (box36647_11_gram89_run24_eq)))

private def box36647_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram89_run24 0 0 4 5 (37184014893587) false).map Grid.toRows)
private def box36647_11_gram89_left : Option (Grid 11) := box36647_11_gram89_leftRows.map Grid.ofRows
private theorem box36647_11_gram89_left_eq : splitChild? row36647Orientation.signs box36647_11_gram89_run24 0 0 4 5 (37184014893587) false = box36647_11_gram89_left := by decide +kernel

private def box36647_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram89_run24 0 0 4 5 (37184014893587) true).map Grid.toRows)
private def box36647_11_gram89_right : Option (Grid 11) := box36647_11_gram89_rightRows.map Grid.ofRows
private theorem box36647_11_gram89_right_eq : splitChild? row36647Orientation.signs box36647_11_gram89_run24 0 0 4 5 (37184014893587) true = box36647_11_gram89_right := by decide +kernel

private def box36647_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram89_left.bind (run row36647Orientation.signs 8 0x521050979564708364528742806190415021821082a681a621a6749542658694819495649164725461547492645242514051))).map Grid.toRows)
private def box36647_11_gram90_run0 : Option (Grid 11) := box36647_11_gram90_run0Rows.map Grid.ofRows
private theorem box36647_11_gram90_run0_eq : (box36647_11_gram89_left.bind (run row36647Orientation.signs 8 0x521050979564708364528742806190415021821082a681a621a6749542658694819495649164725461547492645242514051)) = box36647_11_gram90_run0 := by decide +kernel

private def box36647_11_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram90_run0.bind (run row36647Orientation.signs 8 0x521050979564708364528742806190415021821082a681a621a67495426586948194))).map Grid.toRows)
private def box36647_11_gram90_run8 : Option (Grid 11) := box36647_11_gram90_run8Rows.map Grid.ofRows
private theorem box36647_11_gram90_run8_eq : (box36647_11_gram90_run0.bind (run row36647Orientation.signs 8 0x521050979564708364528742806190415021821082a681a621a67495426586948194)) = box36647_11_gram90_run8 := by decide +kernel

private def box36647_11_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram90_run8.bind (run row36647Orientation.signs 8 0x521050979564708364528742806190415021))).map Grid.toRows)
private def box36647_11_gram90_run16 : Option (Grid 11) := box36647_11_gram90_run16Rows.map Grid.ofRows
private theorem box36647_11_gram90_run16_eq : (box36647_11_gram90_run8.bind (run row36647Orientation.signs 8 0x521050979564708364528742806190415021)) = box36647_11_gram90_run16 := by decide +kernel

private def box36647_11_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram90_run16.bind (run row36647Orientation.signs 1 0x5210))).map Grid.toRows)
private def box36647_11_gram90_run24 : Option (Grid 11) := box36647_11_gram90_run24Rows.map Grid.ofRows
private theorem box36647_11_gram90_run24_eq : (box36647_11_gram90_run16.bind (run row36647Orientation.signs 1 0x5210)) = box36647_11_gram90_run24 := by decide +kernel

private theorem box36647_11_gram90_run : box36647_11_gram89_left.bind (run row36647Orientation.signs 25 0x521050979564708364528742806190415021821082a681a621a6749542658694819495649164725461547492645242514051) = box36647_11_gram90_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x521050979564708364528742806190415021821082a681a621a6749542658694819495649164725461547492645242514051 box36647_11_gram90_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x521050979564708364528742806190415021821082a681a621a67495426586948194 box36647_11_gram90_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x521050979564708364528742806190415021 box36647_11_gram90_run16_eq (box36647_11_gram90_run24_eq)))

def box36647_11_gram90 : Tree 11 := .close 25 0x521050979564708364528742806190415021821082a681a621a6749542658694819495649164725461547492645242514051
private theorem box36647_11_gram90_checked : box36647_11_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram90_run (by decide +kernel)

private def box36647_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram89_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_11_gram91_run0 : Option (Grid 11) := box36647_11_gram91_run0Rows.map Grid.ofRows
private theorem box36647_11_gram91_run0_eq : (box36647_11_gram89_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_11_gram91_run0 := by decide +kernel

private theorem box36647_11_gram91_run : box36647_11_gram89_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_11_gram91_run0 :=
  box36647_11_gram91_run0_eq

def box36647_11_gram91 : Tree 11 := .close 1 0x6541
private theorem box36647_11_gram91_checked : box36647_11_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram91_run (by decide +kernel)

def box36647_11_gram89 : Tree 11 := .split 26 0x8061605286a1506181a68065869481948564916492546452605286a19541502121a6a2654265a16586a481949864916461546152 4 5 (37184014893587) box36647_11_gram90 box36647_11_gram91
private theorem box36647_11_gram89_checked : box36647_11_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram89_run box36647_11_gram89_left_eq box36647_11_gram89_right_eq box36647_11_gram90_checked box36647_11_gram91_checked

def box36647_11_gram85 : Tree 11 := .split 6 0x9154a4524265216561949564 5 6 (87089276379343) box36647_11_gram86 box36647_11_gram89
private theorem box36647_11_gram85_checked : box36647_11_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram85_run box36647_11_gram85_left_eq box36647_11_gram85_right_eq box36647_11_gram86_checked box36647_11_gram89_checked

def box36647_11_gram69 : Tree 11 := .split 6 0x6152425121a6619491549564 4 6 (-174423483979418) box36647_11_gram70 box36647_11_gram85
theorem box36647_11_gram69_checked : box36647_11_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram69_run box36647_11_gram69_left_eq box36647_11_gram69_right_eq box36647_11_gram70_checked box36647_11_gram85_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
