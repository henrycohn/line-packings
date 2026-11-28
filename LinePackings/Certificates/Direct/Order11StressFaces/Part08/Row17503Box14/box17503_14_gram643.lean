module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram631_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram643_run0 : Option (Grid 11) := box17503_14_gram643_run0Rows.map Grid.ofRows
private theorem box17503_14_gram643_run0_eq : (box17503_14_gram631_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram643_run0 := by decide +kernel

private theorem box17503_14_gram643_run : box17503_14_gram631_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram643_run0 :=
  box17503_14_gram643_run0_eq

private def box17503_14_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram643_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram643_left : Option (Grid 11) := box17503_14_gram643_leftRows.map Grid.ofRows
private theorem box17503_14_gram643_left_eq : splitChild? row17503Orientation.signs box17503_14_gram643_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram643_left := by decide +kernel

private def box17503_14_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram643_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram643_right : Option (Grid 11) := box17503_14_gram643_rightRows.map Grid.ofRows
private theorem box17503_14_gram643_right_eq : splitChild? row17503Orientation.signs box17503_14_gram643_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram643_right := by decide +kernel

private def box17503_14_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram643_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram644_run0 : Option (Grid 11) := box17503_14_gram644_run0Rows.map Grid.ofRows
private theorem box17503_14_gram644_run0_eq : (box17503_14_gram643_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram644_run0 := by decide +kernel

private theorem box17503_14_gram644_run : box17503_14_gram643_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram644_run0 :=
  box17503_14_gram644_run0_eq

private def box17503_14_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram644_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram644_left : Option (Grid 11) := box17503_14_gram644_leftRows.map Grid.ofRows
private theorem box17503_14_gram644_left_eq : splitChild? row17503Orientation.signs box17503_14_gram644_run0 0 0 1 8 (188687280159868) false = box17503_14_gram644_left := by decide +kernel

private def box17503_14_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram644_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram644_right : Option (Grid 11) := box17503_14_gram644_rightRows.map Grid.ofRows
private theorem box17503_14_gram644_right_eq : splitChild? row17503Orientation.signs box17503_14_gram644_run0 0 0 1 8 (188687280159868) true = box17503_14_gram644_right := by decide +kernel

private def box17503_14_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram644_left.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a087a582a575a154a1a25151a8a0818031))).map Grid.toRows)
private def box17503_14_gram645_run0 : Option (Grid 11) := box17503_14_gram645_run0Rows.map Grid.ofRows
private theorem box17503_14_gram645_run0_eq : (box17503_14_gram644_left.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a087a582a575a154a1a25151a8a0818031)) = box17503_14_gram645_run0 := by decide +kernel

private def box17503_14_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram645_run0.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram645_run8 : Option (Grid 11) := box17503_14_gram645_run8Rows.map Grid.ofRows
private theorem box17503_14_gram645_run8_eq : (box17503_14_gram645_run0.bind (run row17503Orientation.signs 8 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a0)) = box17503_14_gram645_run8 := by decide +kernel

private def box17503_14_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram645_run8.bind (run row17503Orientation.signs 5 0xa28582a0a25121a0a285))).map Grid.toRows)
private def box17503_14_gram645_run16 : Option (Grid 11) := box17503_14_gram645_run16Rows.map Grid.ofRows
private theorem box17503_14_gram645_run16_eq : (box17503_14_gram645_run8.bind (run row17503Orientation.signs 5 0xa28582a0a25121a0a285)) = box17503_14_gram645_run16 := by decide +kernel

private theorem box17503_14_gram645_run : box17503_14_gram644_left.bind (run row17503Orientation.signs 21 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a087a582a575a154a1a25151a8a0818031) = box17503_14_gram645_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a087a582a575a154a1a25151a8a0818031 box17503_14_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a0 box17503_14_gram645_run8_eq (box17503_14_gram645_run16_eq))

private def box17503_14_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram645_run16 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram645_left : Option (Grid 11) := box17503_14_gram645_leftRows.map Grid.ofRows
private theorem box17503_14_gram645_left_eq : splitChild? row17503Orientation.signs box17503_14_gram645_run16 0 0 1 10 (95875114386181) false = box17503_14_gram645_left := by decide +kernel

private def box17503_14_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram645_run16 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram645_right : Option (Grid 11) := box17503_14_gram645_rightRows.map Grid.ofRows
private theorem box17503_14_gram645_right_eq : splitChild? row17503Orientation.signs box17503_14_gram645_run16 0 0 1 10 (95875114386181) true = box17503_14_gram645_right := by decide +kernel

private def box17503_14_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram645_left.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081a25121a0))).map Grid.toRows)
private def box17503_14_gram646_run0 : Option (Grid 11) := box17503_14_gram646_run0Rows.map Grid.ofRows
private theorem box17503_14_gram646_run0_eq : (box17503_14_gram645_left.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081a25121a0)) = box17503_14_gram646_run0 := by decide +kernel

private def box17503_14_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram646_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a94182a021a0))).map Grid.toRows)
private def box17503_14_gram646_run8 : Option (Grid 11) := box17503_14_gram646_run8Rows.map Grid.ofRows
private theorem box17503_14_gram646_run8_eq : (box17503_14_gram646_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a94182a021a0)) = box17503_14_gram646_run8 := by decide +kernel

private def box17503_14_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram646_run8.bind (run row17503Orientation.signs 5 0x429882a772969276a285))).map Grid.toRows)
private def box17503_14_gram646_run16 : Option (Grid 11) := box17503_14_gram646_run16Rows.map Grid.ofRows
private theorem box17503_14_gram646_run16_eq : (box17503_14_gram646_run8.bind (run row17503Orientation.signs 5 0x429882a772969276a285)) = box17503_14_gram646_run16 := by decide +kernel

private theorem box17503_14_gram646_run : box17503_14_gram645_left.bind (run row17503Orientation.signs 21 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081a25121a0) = box17503_14_gram646_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081a25121a0 box17503_14_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a772969276a28597a192a142a1a2517251a94182a021a0 box17503_14_gram646_run8_eq (box17503_14_gram646_run16_eq))

def box17503_14_gram646 : Tree 11 := .close 21 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081a25121a0
private theorem box17503_14_gram646_checked : box17503_14_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram645_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram646_run (by decide +kernel)

private def box17503_14_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram645_right.bind (run row17503Orientation.signs 8 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a2517251a94121a091a851a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram647_run0 : Option (Grid 11) := box17503_14_gram647_run0Rows.map Grid.ofRows
private theorem box17503_14_gram647_run0_eq : (box17503_14_gram645_right.bind (run row17503Orientation.signs 8 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a2517251a94121a091a851a8918484a1a081)) = box17503_14_gram647_run0 := by decide +kernel

private def box17503_14_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram647_run0.bind (run row17503Orientation.signs 8 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a251))).map Grid.toRows)
private def box17503_14_gram647_run8 : Option (Grid 11) := box17503_14_gram647_run8Rows.map Grid.ofRows
private theorem box17503_14_gram647_run8_eq : (box17503_14_gram647_run0.bind (run row17503Orientation.signs 8 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a251)) = box17503_14_gram647_run8 := by decide +kernel

private def box17503_14_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram647_run8.bind (run row17503Orientation.signs 8 0x8294429392434392934292a142a1a271a25121a0321021a9))).map Grid.toRows)
private def box17503_14_gram647_run16 : Option (Grid 11) := box17503_14_gram647_run16Rows.map Grid.ofRows
private theorem box17503_14_gram647_run16_eq : (box17503_14_gram647_run8.bind (run row17503Orientation.signs 8 0x8294429392434392934292a142a1a271a25121a0321021a9)) = box17503_14_gram647_run16 := by decide +kernel

private def box17503_14_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram647_run16.bind (run row17503Orientation.signs 4 0x8294429392434392))).map Grid.toRows)
private def box17503_14_gram647_run24 : Option (Grid 11) := box17503_14_gram647_run24Rows.map Grid.ofRows
private theorem box17503_14_gram647_run24_eq : (box17503_14_gram647_run16.bind (run row17503Orientation.signs 4 0x8294429392434392)) = box17503_14_gram647_run24 := by decide +kernel

private theorem box17503_14_gram647_run : box17503_14_gram645_right.bind (run row17503Orientation.signs 28 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a2517251a94121a091a851a8918484a1a081) = box17503_14_gram647_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a2517251a94121a091a851a8918484a1a081 box17503_14_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a251 box17503_14_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8294429392434392934292a142a1a271a25121a0321021a9 box17503_14_gram647_run16_eq (box17503_14_gram647_run24_eq)))

def box17503_14_gram647 : Tree 11 := .close 28 0x8294429392434392934292a142a1a271a25121a0321021a9429872969276938497a192a14381a2517251a94121a091a851a8918484a1a081
private theorem box17503_14_gram647_checked : box17503_14_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram645_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram647_run (by decide +kernel)

def box17503_14_gram645 : Tree 11 := .split 21 0xa28582a0a25121a0a28582a0a251425121a0a25121a0a25121a087a582a575a154a1a25151a8a0818031 1 10 (95875114386181) box17503_14_gram646 box17503_14_gram647
private theorem box17503_14_gram645_checked : box17503_14_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram644_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram645_run box17503_14_gram645_left_eq box17503_14_gram645_right_eq box17503_14_gram646_checked box17503_14_gram647_checked

private def box17503_14_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram644_right.bind (run row17503Orientation.signs 8 0x90a1a941a0419041403191a851a84381a08184318031))).map Grid.toRows)
private def box17503_14_gram648_run0 : Option (Grid 11) := box17503_14_gram648_run0Rows.map Grid.ofRows
private theorem box17503_14_gram648_run0_eq : (box17503_14_gram644_right.bind (run row17503Orientation.signs 8 0x90a1a941a0419041403191a851a84381a08184318031)) = box17503_14_gram648_run0 := by decide +kernel

private def box17503_14_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram648_run0.bind (run row17503Orientation.signs 3 0x90a1a941a041))).map Grid.toRows)
private def box17503_14_gram648_run8 : Option (Grid 11) := box17503_14_gram648_run8Rows.map Grid.ofRows
private theorem box17503_14_gram648_run8_eq : (box17503_14_gram648_run0.bind (run row17503Orientation.signs 3 0x90a1a941a041)) = box17503_14_gram648_run8 := by decide +kernel

private theorem box17503_14_gram648_run : box17503_14_gram644_right.bind (run row17503Orientation.signs 11 0x90a1a941a0419041403191a851a84381a08184318031) = box17503_14_gram648_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90a1a941a0419041403191a851a84381a08184318031 box17503_14_gram648_run0_eq (box17503_14_gram648_run8_eq)

private def box17503_14_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram648_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram648_left : Option (Grid 11) := box17503_14_gram648_leftRows.map Grid.ofRows
private theorem box17503_14_gram648_left_eq : splitChild? row17503Orientation.signs box17503_14_gram648_run8 0 0 1 10 (95875114386181) false = box17503_14_gram648_left := by decide +kernel

private def box17503_14_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram648_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram648_right : Option (Grid 11) := box17503_14_gram648_rightRows.map Grid.ofRows
private theorem box17503_14_gram648_right_eq : splitChild? row17503Orientation.signs box17503_14_gram648_run8 0 0 1 10 (95875114386181) true = box17503_14_gram648_right := by decide +kernel

private def box17503_14_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram648_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a8a081))).map Grid.toRows)
private def box17503_14_gram649_run0 : Option (Grid 11) := box17503_14_gram649_run0Rows.map Grid.ofRows
private theorem box17503_14_gram649_run0_eq : (box17503_14_gram648_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a8a081)) = box17503_14_gram649_run0 := by decide +kernel

private theorem box17503_14_gram649_run : box17503_14_gram648_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a8a081) = box17503_14_gram649_run0 :=
  box17503_14_gram649_run0_eq

private def box17503_14_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram649_run0 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram649_left : Option (Grid 11) := box17503_14_gram649_leftRows.map Grid.ofRows
private theorem box17503_14_gram649_left_eq : splitChild? row17503Orientation.signs box17503_14_gram649_run0 0 0 8 10 (-95875114386182) false = box17503_14_gram649_left := by decide +kernel

private def box17503_14_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram649_run0 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram649_right : Option (Grid 11) := box17503_14_gram649_rightRows.map Grid.ofRows
private theorem box17503_14_gram649_right_eq : splitChild? row17503Orientation.signs box17503_14_gram649_run0 0 0 8 10 (-95875114386182) true = box17503_14_gram649_right := by decide +kernel

private def box17503_14_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram649_left.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a893849184908484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram650_run0 : Option (Grid 11) := box17503_14_gram650_run0Rows.map Grid.ofRows
private theorem box17503_14_gram650_run0_eq : (box17503_14_gram649_left.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a893849184908484a140a1a381a081a25121a0)) = box17503_14_gram650_run0 := by decide +kernel

private def box17503_14_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run0.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a89384))).map Grid.toRows)
private def box17503_14_gram650_run8 : Option (Grid 11) := box17503_14_gram650_run8Rows.map Grid.ofRows
private theorem box17503_14_gram650_run8_eq : (box17503_14_gram650_run0.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a89384)) = box17503_14_gram650_run8 := by decide +kernel

private def box17503_14_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run8.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a143817251))).map Grid.toRows)
private def box17503_14_gram650_run16 : Option (Grid 11) := box17503_14_gram650_run16Rows.map Grid.ofRows
private theorem box17503_14_gram650_run16_eq : (box17503_14_gram650_run8.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a143817251)) = box17503_14_gram650_run16 := by decide +kernel

private def box17503_14_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run16.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a8))).map Grid.toRows)
private def box17503_14_gram650_run24 : Option (Grid 11) := box17503_14_gram650_run24Rows.map Grid.ofRows
private theorem box17503_14_gram650_run24_eq : (box17503_14_gram650_run16.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a8)) = box17503_14_gram650_run24 := by decide +kernel

private def box17503_14_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run24.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251))).map Grid.toRows)
private def box17503_14_gram650_run32 : Option (Grid 11) := box17503_14_gram650_run32Rows.map Grid.ofRows
private theorem box17503_14_gram650_run32_eq : (box17503_14_gram650_run24.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251)) = box17503_14_gram650_run32 := by decide +kernel

private def box17503_14_gram650_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run32.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130))).map Grid.toRows)
private def box17503_14_gram650_run40 : Option (Grid 11) := box17503_14_gram650_run40Rows.map Grid.ofRows
private theorem box17503_14_gram650_run40_eq : (box17503_14_gram650_run32.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130)) = box17503_14_gram650_run40 := by decide +kernel

private def box17503_14_gram650_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run40.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a1))).map Grid.toRows)
private def box17503_14_gram650_run48 : Option (Grid 11) := box17503_14_gram650_run48Rows.map Grid.ofRows
private theorem box17503_14_gram650_run48_eq : (box17503_14_gram650_run40.bind (run row17503Orientation.signs 8 0x32a8a397a2858294938482544293976292a1)) = box17503_14_gram650_run48 := by decide +kernel

private def box17503_14_gram650_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram650_run48.bind (run row17503Orientation.signs 1 0x32a8))).map Grid.toRows)
private def box17503_14_gram650_run56 : Option (Grid 11) := box17503_14_gram650_run56Rows.map Grid.ofRows
private theorem box17503_14_gram650_run56_eq : (box17503_14_gram650_run48.bind (run row17503Orientation.signs 1 0x32a8)) = box17503_14_gram650_run56 := by decide +kernel

private theorem box17503_14_gram650_run : box17503_14_gram649_left.bind (run row17503Orientation.signs 57 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a893849184908484a140a1a381a081a25121a0) = box17503_14_gram650_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a893849184908484a140a1a381a081a25121a0 box17503_14_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a89384 box17503_14_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a143817251 box17503_14_gram650_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a8 box17503_14_gram650_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251 box17503_14_gram650_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130 box17503_14_gram650_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x32a8a397a2858294938482544293976292a1 box17503_14_gram650_run48_eq (box17503_14_gram650_run56_eq)))))))

def box17503_14_gram650 : Tree 11 := .close 57 0x32a8a397a2858294938482544293976292a142a14381a2517251a941849091802130321042987296927682a5905292a1a251725142513251403150212130321095a893a89276954397a175a154a1438172513251a94121a053a891a851a850a893849184908484a140a1a381a081a25121a0
private theorem box17503_14_gram650_checked : box17503_14_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram650_run (by decide +kernel)

private def box17503_14_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram649_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821a772969276938497a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram651_run0 : Option (Grid 11) := box17503_14_gram651_run0Rows.map Grid.ofRows
private theorem box17503_14_gram651_run0_eq : (box17503_14_gram649_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821a772969276938497a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0)) = box17503_14_gram651_run0 := by decide +kernel

private def box17503_14_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram651_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821a772969276938497a192a1a2517251a94121a0))).map Grid.toRows)
private def box17503_14_gram651_run8 : Option (Grid 11) := box17503_14_gram651_run8Rows.map Grid.ofRows
private theorem box17503_14_gram651_run8_eq : (box17503_14_gram651_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821a772969276938497a192a1a2517251a94121a0)) = box17503_14_gram651_run8 := by decide +kernel

private def box17503_14_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram651_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a821a77296))).map Grid.toRows)
private def box17503_14_gram651_run16 : Option (Grid 11) := box17503_14_gram651_run16Rows.map Grid.ofRows
private theorem box17503_14_gram651_run16_eq : (box17503_14_gram651_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a821a77296)) = box17503_14_gram651_run16 := by decide +kernel

private theorem box17503_14_gram651_run : box17503_14_gram649_right.bind (run row17503Orientation.signs 22 0x321032a921a993a821a772969276938497a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0) = box17503_14_gram651_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a821a772969276938497a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0 box17503_14_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a821a772969276938497a192a1a2517251a94121a0 box17503_14_gram651_run8_eq (box17503_14_gram651_run16_eq))

def box17503_14_gram651 : Tree 11 := .close 22 0x321032a921a993a821a772969276938497a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0
private theorem box17503_14_gram651_checked : box17503_14_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram649_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram651_run (by decide +kernel)

def box17503_14_gram649 : Tree 11 := .split 8 0xa25121a0a25121a075a1a25151a8a081 8 10 (-95875114386182) box17503_14_gram650 box17503_14_gram651
private theorem box17503_14_gram649_checked : box17503_14_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram648_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram649_run box17503_14_gram649_left_eq box17503_14_gram649_right_eq box17503_14_gram650_checked box17503_14_gram651_checked

private def box17503_14_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram648_right.bind (run row17503Orientation.signs 8 0xa251a041403121a074a143817451a251215051a850a891a451a484a154a1a081))).map Grid.toRows)
private def box17503_14_gram652_run0 : Option (Grid 11) := box17503_14_gram652_run0Rows.map Grid.ofRows
private theorem box17503_14_gram652_run0_eq : (box17503_14_gram648_right.bind (run row17503Orientation.signs 8 0xa251a041403121a074a143817451a251215051a850a891a451a484a154a1a081)) = box17503_14_gram652_run0 := by decide +kernel

private def box17503_14_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram652_run0.bind (run row17503Orientation.signs 8 0xa251a041403121a074a143817451a251))).map Grid.toRows)
private def box17503_14_gram652_run8 : Option (Grid 11) := box17503_14_gram652_run8Rows.map Grid.ofRows
private theorem box17503_14_gram652_run8_eq : (box17503_14_gram652_run0.bind (run row17503Orientation.signs 8 0xa251a041403121a074a143817451a251)) = box17503_14_gram652_run8 := by decide +kernel

private theorem box17503_14_gram652_run : box17503_14_gram648_right.bind (run row17503Orientation.signs 16 0xa251a041403121a074a143817451a251215051a850a891a451a484a154a1a081) = box17503_14_gram652_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251a041403121a074a143817451a251215051a850a891a451a484a154a1a081 box17503_14_gram652_run0_eq (box17503_14_gram652_run8_eq)

private def box17503_14_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram652_run8 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram652_left : Option (Grid 11) := box17503_14_gram652_leftRows.map Grid.ofRows
private theorem box17503_14_gram652_left_eq : splitChild? row17503Orientation.signs box17503_14_gram652_run8 0 0 8 10 (-95875114386182) false = box17503_14_gram652_left := by decide +kernel

private def box17503_14_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram652_run8 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram652_right : Option (Grid 11) := box17503_14_gram652_rightRows.map Grid.ofRows
private theorem box17503_14_gram652_right_eq : splitChild? row17503Orientation.signs box17503_14_gram652_run8 0 0 8 10 (-95875114386182) true = box17503_14_gram652_right := by decide +kernel

private def box17503_14_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram652_left.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram653_run0 : Option (Grid 11) := box17503_14_gram653_run0Rows.map Grid.ofRows
private theorem box17503_14_gram653_run0_eq : (box17503_14_gram652_left.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a053a891a851a8a381a081a25121a0)) = box17503_14_gram653_run0 := by decide +kernel

private def box17503_14_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram653_run0.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a941))).map Grid.toRows)
private def box17503_14_gram653_run8 : Option (Grid 11) := box17503_14_gram653_run8Rows.map Grid.ofRows
private theorem box17503_14_gram653_run8_eq : (box17503_14_gram653_run0.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a941)) = box17503_14_gram653_run8 := by decide +kernel

private def box17503_14_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram653_run8.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a2517251425132518231213032103251213032104351))).map Grid.toRows)
private def box17503_14_gram653_run16 : Option (Grid 11) := box17503_14_gram653_run16Rows.map Grid.ofRows
private theorem box17503_14_gram653_run16_eq : (box17503_14_gram653_run8.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a2517251425132518231213032103251213032104351)) = box17503_14_gram653_run16 := by decide +kernel

private def box17503_14_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram653_run16.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a25172514251))).map Grid.toRows)
private def box17503_14_gram653_run24 : Option (Grid 11) := box17503_14_gram653_run24Rows.map Grid.ofRows
private theorem box17503_14_gram653_run24_eq : (box17503_14_gram653_run16.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a25172514251)) = box17503_14_gram653_run24 := by decide +kernel

private def box17503_14_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram653_run24.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a17251325182312130))).map Grid.toRows)
private def box17503_14_gram653_run32 : Option (Grid 11) := box17503_14_gram653_run32Rows.map Grid.ofRows
private theorem box17503_14_gram653_run32_eq : (box17503_14_gram653_run24.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276a285a692637292a17251325182312130)) = box17503_14_gram653_run32 := by decide +kernel

private def box17503_14_gram653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram653_run32.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276))).map Grid.toRows)
private def box17503_14_gram653_run40 : Option (Grid 11) := box17503_14_gram653_run40Rows.map Grid.ofRows
private theorem box17503_14_gram653_run40_eq : (box17503_14_gram653_run32.bind (run row17503Orientation.signs 8 0x321021766194643272a142a1321064a74276)) = box17503_14_gram653_run40 := by decide +kernel

private def box17503_14_gram653_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram653_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram653_run48 : Option (Grid 11) := box17503_14_gram653_run48Rows.map Grid.ofRows
private theorem box17503_14_gram653_run48_eq : (box17503_14_gram653_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram653_run48 := by decide +kernel

private theorem box17503_14_gram653_run : box17503_14_gram652_left.bind (run row17503Orientation.signs 49 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a053a891a851a8a381a081a25121a0) = box17503_14_gram653_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a053a891a851a8a381a081a25121a0 box17503_14_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a941 box17503_14_gram653_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a2517251425132518231213032103251213032104351 box17503_14_gram653_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a25172514251 box17503_14_gram653_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321021766194643272a142a1321064a74276a285a692637292a17251325182312130 box17503_14_gram653_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321021766194643272a142a1321064a74276 box17503_14_gram653_run40_eq (box17503_14_gram653_run48_eq))))))

def box17503_14_gram653 : Tree 11 := .close 49 0x321021766194643272a142a1321064a74276a285a692637292a1725132518231213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_14_gram653_checked : box17503_14_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram652_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram653_run (by decide +kernel)

private def box17503_14_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram652_right.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a851a89384918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram654_run0 : Option (Grid 11) := box17503_14_gram654_run0Rows.map Grid.ofRows
private theorem box17503_14_gram654_run0_eq : (box17503_14_gram652_right.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a851a89384918484a1a381a081a25121a0)) = box17503_14_gram654_run0 := by decide +kernel

private def box17503_14_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_run0.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a8))).map Grid.toRows)
private def box17503_14_gram654_run8 : Option (Grid 11) := box17503_14_gram654_run8Rows.map Grid.ofRows
private theorem box17503_14_gram654_run8_eq : (box17503_14_gram654_run0.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a8)) = box17503_14_gram654_run8 := by decide +kernel

private def box17503_14_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_run8.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a5))).map Grid.toRows)
private def box17503_14_gram654_run16 : Option (Grid 11) := box17503_14_gram654_run16Rows.map Grid.ofRows
private theorem box17503_14_gram654_run16_eq : (box17503_14_gram654_run8.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a5)) = box17503_14_gram654_run16 := by decide +kernel

private def box17503_14_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_run16.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a03210))).map Grid.toRows)
private def box17503_14_gram654_run24 : Option (Grid 11) := box17503_14_gram654_run24Rows.map Grid.ofRows
private theorem box17503_14_gram654_run24_eq : (box17503_14_gram654_run16.bind (run row17503Orientation.signs 8 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a03210)) = box17503_14_gram654_run24 := by decide +kernel

private def box17503_14_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_run24.bind (run row17503Orientation.signs 8 0x729692a1a251325121303210325121303210927632512130325121303210725132512130325121303210))).map Grid.toRows)
private def box17503_14_gram654_run32 : Option (Grid 11) := box17503_14_gram654_run32Rows.map Grid.ofRows
private theorem box17503_14_gram654_run32_eq : (box17503_14_gram654_run24.bind (run row17503Orientation.signs 8 0x729692a1a251325121303210325121303210927632512130325121303210725132512130325121303210)) = box17503_14_gram654_run32 := by decide +kernel

private def box17503_14_gram654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_run32.bind (run row17503Orientation.signs 8 0x729692a1a2513251213032103251213032109276325121303251))).map Grid.toRows)
private def box17503_14_gram654_run40 : Option (Grid 11) := box17503_14_gram654_run40Rows.map Grid.ofRows
private theorem box17503_14_gram654_run40_eq : (box17503_14_gram654_run32.bind (run row17503Orientation.signs 8 0x729692a1a2513251213032103251213032109276325121303251)) = box17503_14_gram654_run40 := by decide +kernel

private def box17503_14_gram654_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_run40.bind (run row17503Orientation.signs 5 0x729692a1a25132512130))).map Grid.toRows)
private def box17503_14_gram654_run48 : Option (Grid 11) := box17503_14_gram654_run48Rows.map Grid.ofRows
private theorem box17503_14_gram654_run48_eq : (box17503_14_gram654_run40.bind (run row17503Orientation.signs 5 0x729692a1a25132512130)) = box17503_14_gram654_run48 := by decide +kernel

private theorem box17503_14_gram654_run : box17503_14_gram652_right.bind (run row17503Orientation.signs 53 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a851a89384918484a1a381a081a25121a0) = box17503_14_gram654_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a851a89384918484a1a381a081a25121a0 box17503_14_gram654_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a8 box17503_14_gram654_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a5 box17503_14_gram654_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a03210 box17503_14_gram654_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x729692a1a251325121303210325121303210927632512130325121303210725132512130325121303210 box17503_14_gram654_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x729692a1a2513251213032103251213032109276325121303251 box17503_14_gram654_run40_eq (box17503_14_gram654_run48_eq))))))

private def box17503_14_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram654_run48 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram654_left : Option (Grid 11) := box17503_14_gram654_leftRows.map Grid.ofRows
private theorem box17503_14_gram654_left_eq : splitChild? row17503Orientation.signs box17503_14_gram654_run48 0 0 1 8 (194676495040075) false = box17503_14_gram654_left := by decide +kernel

private def box17503_14_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram654_run48 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram654_right : Option (Grid 11) := box17503_14_gram654_rightRows.map Grid.ofRows
private theorem box17503_14_gram654_right_eq : splitChild? row17503Orientation.signs box17503_14_gram654_run48 0 0 1 8 (194676495040075) true = box17503_14_gram654_right := by decide +kernel

private def box17503_14_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381))).map Grid.toRows)
private def box17503_14_gram655_run0 : Option (Grid 11) := box17503_14_gram655_run0Rows.map Grid.ofRows
private theorem box17503_14_gram655_run0_eq : (box17503_14_gram654_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381)) = box17503_14_gram655_run0 := by decide +kernel

private def box17503_14_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram655_run0.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_14_gram655_run8 : Option (Grid 11) := box17503_14_gram655_run8Rows.map Grid.ofRows
private theorem box17503_14_gram655_run8_eq : (box17503_14_gram655_run0.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_14_gram655_run8 := by decide +kernel

private theorem box17503_14_gram655_run : box17503_14_gram654_left.bind (run row17503Orientation.signs 11 0x321032a921a993a89276918497a3a94384a1a3814381) = box17503_14_gram655_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a89276918497a3a94384a1a3814381 box17503_14_gram655_run0_eq (box17503_14_gram655_run8_eq)

def box17503_14_gram655 : Tree 11 := .close 11 0x321032a921a993a89276918497a3a94384a1a3814381
private theorem box17503_14_gram655_checked : box17503_14_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram654_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram655_run (by decide +kernel)

private def box17503_14_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram654_right.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a192a1a381a081a2517251803121303210))).map Grid.toRows)
private def box17503_14_gram656_run0 : Option (Grid 11) := box17503_14_gram656_run0Rows.map Grid.ofRows
private theorem box17503_14_gram656_run0_eq : (box17503_14_gram654_right.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a192a1a381a081a2517251803121303210)) = box17503_14_gram656_run0 := by decide +kernel

private def box17503_14_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram656_run0.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a1))).map Grid.toRows)
private def box17503_14_gram656_run8 : Option (Grid 11) := box17503_14_gram656_run8Rows.map Grid.ofRows
private theorem box17503_14_gram656_run8_eq : (box17503_14_gram656_run0.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a1)) = box17503_14_gram656_run8 := by decide +kernel

private def box17503_14_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram656_run8.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a8))).map Grid.toRows)
private def box17503_14_gram656_run16 : Option (Grid 11) := box17503_14_gram656_run16Rows.map Grid.ofRows
private theorem box17503_14_gram656_run16_eq : (box17503_14_gram656_run8.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a8)) = box17503_14_gram656_run16 := by decide +kernel

private def box17503_14_gram656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram656_run16.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a2517251))).map Grid.toRows)
private def box17503_14_gram656_run24 : Option (Grid 11) := box17503_14_gram656_run24Rows.map Grid.ofRows
private theorem box17503_14_gram656_run24_eq : (box17503_14_gram656_run16.bind (run row17503Orientation.signs 8 0x21766194645371536592637275a154a192a14351a2517251)) = box17503_14_gram656_run24 := by decide +kernel

private def box17503_14_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram656_run24.bind (run row17503Orientation.signs 4 0x2176619464537153))).map Grid.toRows)
private def box17503_14_gram656_run32 : Option (Grid 11) := box17503_14_gram656_run32Rows.map Grid.ofRows
private theorem box17503_14_gram656_run32_eq : (box17503_14_gram656_run24.bind (run row17503Orientation.signs 4 0x2176619464537153)) = box17503_14_gram656_run32 := by decide +kernel

private theorem box17503_14_gram656_run : box17503_14_gram654_right.bind (run row17503Orientation.signs 36 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a192a1a381a081a2517251803121303210) = box17503_14_gram656_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a192a1a381a081a2517251803121303210 box17503_14_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a1 box17503_14_gram656_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a8 box17503_14_gram656_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194645371536592637275a154a192a14351a2517251 box17503_14_gram656_run24_eq (box17503_14_gram656_run32_eq))))

def box17503_14_gram656 : Tree 11 := .close 36 0x21766194645371536592637275a154a192a14351a25172513251a94121a06120321053a891a851a872969276918471839543607287a184a192a1a381a081a2517251803121303210
private theorem box17503_14_gram656_checked : box17503_14_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram654_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram656_run (by decide +kernel)

def box17503_14_gram654 : Tree 11 := .split 53 0x729692a1a25132512130321032512130321092763251213032512130321072513251213032512130321032512130321032512130325121a0321097a8708387a1a25121a093a870a887a597a175a154a1a251a94121a053a891a851a89384918484a1a381a081a25121a0 1 8 (194676495040075) box17503_14_gram655 box17503_14_gram656
private theorem box17503_14_gram654_checked : box17503_14_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram652_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram654_run box17503_14_gram654_left_eq box17503_14_gram654_right_eq box17503_14_gram655_checked box17503_14_gram656_checked

def box17503_14_gram652 : Tree 11 := .split 16 0xa251a041403121a074a143817451a251215051a850a891a451a484a154a1a081 8 10 (-95875114386182) box17503_14_gram653 box17503_14_gram654
private theorem box17503_14_gram652_checked : box17503_14_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram648_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram652_run box17503_14_gram652_left_eq box17503_14_gram652_right_eq box17503_14_gram653_checked box17503_14_gram654_checked

def box17503_14_gram648 : Tree 11 := .split 11 0x90a1a941a0419041403191a851a84381a08184318031 1 10 (95875114386181) box17503_14_gram649 box17503_14_gram652
private theorem box17503_14_gram648_checked : box17503_14_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram644_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram648_run box17503_14_gram648_left_eq box17503_14_gram648_right_eq box17503_14_gram649_checked box17503_14_gram652_checked

def box17503_14_gram644 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (188687280159868) box17503_14_gram645 box17503_14_gram648
private theorem box17503_14_gram644_checked : box17503_14_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram643_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram644_run box17503_14_gram644_left_eq box17503_14_gram644_right_eq box17503_14_gram645_checked box17503_14_gram648_checked

private def box17503_14_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram643_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram657_run0 : Option (Grid 11) := box17503_14_gram657_run0Rows.map Grid.ofRows
private theorem box17503_14_gram657_run0_eq : (box17503_14_gram643_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram657_run0 := by decide +kernel

private theorem box17503_14_gram657_run : box17503_14_gram643_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram657_run0 :=
  box17503_14_gram657_run0_eq

private def box17503_14_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram657_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram657_left : Option (Grid 11) := box17503_14_gram657_leftRows.map Grid.ofRows
private theorem box17503_14_gram657_left_eq : splitChild? row17503Orientation.signs box17503_14_gram657_run0 0 0 1 8 (188687280159868) false = box17503_14_gram657_left := by decide +kernel

private def box17503_14_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram657_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram657_right : Option (Grid 11) := box17503_14_gram657_rightRows.map Grid.ofRows
private theorem box17503_14_gram657_right_eq : splitChild? row17503Orientation.signs box17503_14_gram657_run0 0 0 1 8 (188687280159868) true = box17503_14_gram657_right := by decide +kernel

private def box17503_14_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram657_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_14_gram658_run0 : Option (Grid 11) := box17503_14_gram658_run0Rows.map Grid.ofRows
private theorem box17503_14_gram658_run0_eq : (box17503_14_gram657_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031)) = box17503_14_gram658_run0 := by decide +kernel

private def box17503_14_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram658_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram658_run8 : Option (Grid 11) := box17503_14_gram658_run8Rows.map Grid.ofRows
private theorem box17503_14_gram658_run8_eq : (box17503_14_gram658_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_14_gram658_run8 := by decide +kernel

private theorem box17503_14_gram658_run : box17503_14_gram657_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031) = box17503_14_gram658_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031 box17503_14_gram658_run0_eq (box17503_14_gram658_run8_eq)

private def box17503_14_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram658_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram658_left : Option (Grid 11) := box17503_14_gram658_leftRows.map Grid.ofRows
private theorem box17503_14_gram658_left_eq : splitChild? row17503Orientation.signs box17503_14_gram658_run8 0 0 1 10 (95875114386181) false = box17503_14_gram658_left := by decide +kernel

private def box17503_14_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram658_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram658_right : Option (Grid 11) := box17503_14_gram658_rightRows.map Grid.ofRows
private theorem box17503_14_gram658_right_eq : splitChild? row17503Orientation.signs box17503_14_gram658_run8 0 0 1 10 (95875114386181) true = box17503_14_gram658_right := by decide +kernel

private def box17503_14_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram658_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1))).map Grid.toRows)
private def box17503_14_gram659_run0 : Option (Grid 11) := box17503_14_gram659_run0Rows.map Grid.ofRows
private theorem box17503_14_gram659_run0_eq : (box17503_14_gram658_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1)) = box17503_14_gram659_run0 := by decide +kernel

private def box17503_14_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram659_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_14_gram659_run8 : Option (Grid 11) := box17503_14_gram659_run8Rows.map Grid.ofRows
private theorem box17503_14_gram659_run8_eq : (box17503_14_gram659_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_14_gram659_run8 := by decide +kernel

private theorem box17503_14_gram659_run : box17503_14_gram658_left.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918475a184a1) = box17503_14_gram659_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918475a184a1 box17503_14_gram659_run0_eq (box17503_14_gram659_run8_eq)

def box17503_14_gram659 : Tree 11 := .close 9 0x927697a192a1a981725121a0918475a184a1
private theorem box17503_14_gram659_checked : box17503_14_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram658_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram659_run (by decide +kernel)

private def box17503_14_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram658_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8918475a184a1a081))).map Grid.toRows)
private def box17503_14_gram660_run0 : Option (Grid 11) := box17503_14_gram660_run0Rows.map Grid.ofRows
private theorem box17503_14_gram660_run0_eq : (box17503_14_gram658_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8918475a184a1a081)) = box17503_14_gram660_run0 := by decide +kernel

private def box17503_14_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram660_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251))).map Grid.toRows)
private def box17503_14_gram660_run8 : Option (Grid 11) := box17503_14_gram660_run8Rows.map Grid.ofRows
private theorem box17503_14_gram660_run8_eq : (box17503_14_gram660_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251)) = box17503_14_gram660_run8 := by decide +kernel

private theorem box17503_14_gram660_run : box17503_14_gram658_right.bind (run row17503Orientation.signs 12 0x927697a192a17251a94121a091a851a8918475a184a1a081) = box17503_14_gram660_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a17251a94121a091a851a8918475a184a1a081 box17503_14_gram660_run0_eq (box17503_14_gram660_run8_eq)

def box17503_14_gram660 : Tree 11 := .close 12 0x927697a192a17251a94121a091a851a8918475a184a1a081
private theorem box17503_14_gram660_checked : box17503_14_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram658_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram660_run (by decide +kernel)

def box17503_14_gram658 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031 1 10 (95875114386181) box17503_14_gram659 box17503_14_gram660
private theorem box17503_14_gram658_checked : box17503_14_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram657_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram658_run box17503_14_gram658_left_eq box17503_14_gram658_right_eq box17503_14_gram659_checked box17503_14_gram660_checked

private def box17503_14_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram657_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a154a1a251215091a851a850a8a0818031))).map Grid.toRows)
private def box17503_14_gram661_run0 : Option (Grid 11) := box17503_14_gram661_run0Rows.map Grid.ofRows
private theorem box17503_14_gram661_run0_eq : (box17503_14_gram657_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a154a1a251215091a851a850a8a0818031)) = box17503_14_gram661_run0 := by decide +kernel

private def box17503_14_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram661_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a1))).map Grid.toRows)
private def box17503_14_gram661_run8 : Option (Grid 11) := box17503_14_gram661_run8Rows.map Grid.ofRows
private theorem box17503_14_gram661_run8_eq : (box17503_14_gram661_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a1)) = box17503_14_gram661_run8 := by decide +kernel

private def box17503_14_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram661_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_14_gram661_run16 : Option (Grid 11) := box17503_14_gram661_run16Rows.map Grid.ofRows
private theorem box17503_14_gram661_run16_eq : (box17503_14_gram661_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_14_gram661_run16 := by decide +kernel

private def box17503_14_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram661_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_14_gram661_run24 : Option (Grid 11) := box17503_14_gram661_run24Rows.map Grid.ofRows
private theorem box17503_14_gram661_run24_eq : (box17503_14_gram661_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_14_gram661_run24 := by decide +kernel

private theorem box17503_14_gram661_run : box17503_14_gram657_right.bind (run row17503Orientation.signs 27 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a154a1a251215091a851a850a8a0818031) = box17503_14_gram661_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a154a1a251215091a851a850a8a0818031 box17503_14_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a1 box17503_14_gram661_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_14_gram661_run16_eq (box17503_14_gram661_run24_eq)))

private def box17503_14_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram661_run24 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram661_left : Option (Grid 11) := box17503_14_gram661_leftRows.map Grid.ofRows
private theorem box17503_14_gram661_left_eq : splitChild? row17503Orientation.signs box17503_14_gram661_run24 0 0 1 10 (95875114386181) false = box17503_14_gram661_left := by decide +kernel

private def box17503_14_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram661_run24 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram661_right : Option (Grid 11) := box17503_14_gram661_rightRows.map Grid.ofRows
private theorem box17503_14_gram661_right_eq : splitChild? row17503Orientation.signs box17503_14_gram661_run24 0 0 1 10 (95875114386181) true = box17503_14_gram661_right := by decide +kernel

private def box17503_14_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram661_left.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a94121a051a8918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_14_gram662_run0 : Option (Grid 11) := box17503_14_gram662_run0Rows.map Grid.ofRows
private theorem box17503_14_gram662_run0_eq : (box17503_14_gram661_left.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a94121a051a8918475a184a1a081a25121a0)) = box17503_14_gram662_run0 := by decide +kernel

private def box17503_14_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram662_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a941))).map Grid.toRows)
private def box17503_14_gram662_run8 : Option (Grid 11) := box17503_14_gram662_run8Rows.map Grid.ofRows
private theorem box17503_14_gram662_run8_eq : (box17503_14_gram662_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a941)) = box17503_14_gram662_run8 := by decide +kernel

private def box17503_14_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram662_run8.bind (run row17503Orientation.signs 7 0x439292a142a1a25121a0321021a9))).map Grid.toRows)
private def box17503_14_gram662_run16 : Option (Grid 11) := box17503_14_gram662_run16Rows.map Grid.ofRows
private theorem box17503_14_gram662_run16_eq : (box17503_14_gram662_run8.bind (run row17503Orientation.signs 7 0x439292a142a1a25121a0321021a9)) = box17503_14_gram662_run16 := by decide +kernel

private theorem box17503_14_gram662_run : box17503_14_gram661_left.bind (run row17503Orientation.signs 23 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a94121a051a8918475a184a1a081a25121a0) = box17503_14_gram662_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a94121a051a8918475a184a1a081a25121a0 box17503_14_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a941 box17503_14_gram662_run8_eq (box17503_14_gram662_run16_eq))

def box17503_14_gram662 : Tree 11 := .close 23 0x439292a142a1a25121a0321021a99276938497a14381a25172514251a94121a051a8918475a184a1a081a25121a0
private theorem box17503_14_gram662_checked : box17503_14_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram661_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram662_run (by decide +kernel)

private def box17503_14_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram661_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a051a874a1a081a25121a0))).map Grid.toRows)
private def box17503_14_gram663_run0 : Option (Grid 11) := box17503_14_gram663_run0Rows.map Grid.ofRows
private theorem box17503_14_gram663_run0_eq : (box17503_14_gram661_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a25121a051a874a1a081a25121a0)) = box17503_14_gram663_run0 := by decide +kernel

private def box17503_14_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram663_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_14_gram663_run8 : Option (Grid 11) := box17503_14_gram663_run8Rows.map Grid.ofRows
private theorem box17503_14_gram663_run8_eq : (box17503_14_gram663_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_14_gram663_run8 := by decide +kernel

private theorem box17503_14_gram663_run : box17503_14_gram661_right.bind (run row17503Orientation.signs 10 0xa25121a075a1a25121a051a874a1a081a25121a0) = box17503_14_gram663_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a075a1a25121a051a874a1a081a25121a0 box17503_14_gram663_run0_eq (box17503_14_gram663_run8_eq)

private def box17503_14_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram663_run8 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram663_left : Option (Grid 11) := box17503_14_gram663_leftRows.map Grid.ofRows
private theorem box17503_14_gram663_left_eq : splitChild? row17503Orientation.signs box17503_14_gram663_run8 0 0 8 10 (-83546809029229) false = box17503_14_gram663_left := by decide +kernel

private def box17503_14_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram663_run8 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram663_right : Option (Grid 11) := box17503_14_gram663_rightRows.map Grid.ofRows
private theorem box17503_14_gram663_right_eq : splitChild? row17503Orientation.signs box17503_14_gram663_run8 0 0 8 10 (-83546809029229) true = box17503_14_gram663_right := by decide +kernel

private def box17503_14_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram663_left.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a94121a091a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram664_run0 : Option (Grid 11) := box17503_14_gram664_run0Rows.map Grid.ofRows
private theorem box17503_14_gram664_run0_eq : (box17503_14_gram663_left.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a94121a091a851a850a8918484a1a381a081)) = box17503_14_gram664_run0 := by decide +kernel

private def box17503_14_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram664_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a941))).map Grid.toRows)
private def box17503_14_gram664_run8 : Option (Grid 11) := box17503_14_gram664_run8Rows.map Grid.ofRows
private theorem box17503_14_gram664_run8_eq : (box17503_14_gram664_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a941)) = box17503_14_gram664_run8 := by decide +kernel

private def box17503_14_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram664_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120a210321021a993a84298927682a5))).map Grid.toRows)
private def box17503_14_gram664_run16 : Option (Grid 11) := box17503_14_gram664_run16Rows.map Grid.ofRows
private theorem box17503_14_gram664_run16_eq : (box17503_14_gram664_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425121a05120a210321021a993a84298927682a5)) = box17503_14_gram664_run16 := by decide +kernel

private def box17503_14_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram664_run16.bind (run row17503Orientation.signs 5 0x934242a1a251425121a0))).map Grid.toRows)
private def box17503_14_gram664_run24 : Option (Grid 11) := box17503_14_gram664_run24Rows.map Grid.ofRows
private theorem box17503_14_gram664_run24_eq : (box17503_14_gram664_run16.bind (run row17503Orientation.signs 5 0x934242a1a251425121a0)) = box17503_14_gram664_run24 := by decide +kernel

private theorem box17503_14_gram664_run : box17503_14_gram663_left.bind (run row17503Orientation.signs 29 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a94121a091a851a850a8918484a1a381a081) = box17503_14_gram664_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a94121a091a851a850a8918484a1a381a081 box17503_14_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a941 box17503_14_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a251425121a05120a210321021a993a84298927682a5 box17503_14_gram664_run16_eq (box17503_14_gram664_run24_eq)))

def box17503_14_gram664 : Tree 11 := .close 29 0x934242a1a251425121a05120a210321021a993a84298927682a5938497a192a182a14381a2517251a94121a091a851a850a8918484a1a381a081
private theorem box17503_14_gram664_checked : box17503_14_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram663_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram664_run (by decide +kernel)

private def box17503_14_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram663_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a182a1a25172514251a94121a091a851a8918487a184a1a081))).map Grid.toRows)
private def box17503_14_gram665_run0 : Option (Grid 11) := box17503_14_gram665_run0Rows.map Grid.ofRows
private theorem box17503_14_gram665_run0_eq : (box17503_14_gram663_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a182a1a25172514251a94121a091a851a8918487a184a1a081)) = box17503_14_gram665_run0 := by decide +kernel

private def box17503_14_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram665_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a182a1a25172514251))).map Grid.toRows)
private def box17503_14_gram665_run8 : Option (Grid 11) := box17503_14_gram665_run8Rows.map Grid.ofRows
private theorem box17503_14_gram665_run8_eq : (box17503_14_gram665_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a182a1a25172514251)) = box17503_14_gram665_run8 := by decide +kernel

private def box17503_14_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram665_run8.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_14_gram665_run16 : Option (Grid 11) := box17503_14_gram665_run16Rows.map Grid.ofRows
private theorem box17503_14_gram665_run16_eq : (box17503_14_gram665_run8.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_14_gram665_run16 := by decide +kernel

private theorem box17503_14_gram665_run : box17503_14_gram663_right.bind (run row17503Orientation.signs 19 0x429882a742a77296927697a192a182a1a25172514251a94121a091a851a8918487a184a1a081) = box17503_14_gram665_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x429882a742a77296927697a192a182a1a25172514251a94121a091a851a8918487a184a1a081 box17503_14_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a77296927697a192a182a1a25172514251 box17503_14_gram665_run8_eq (box17503_14_gram665_run16_eq))

def box17503_14_gram665 : Tree 11 := .close 19 0x429882a742a77296927697a192a182a1a25172514251a94121a091a851a8918487a184a1a081
private theorem box17503_14_gram665_checked : box17503_14_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram665_run (by decide +kernel)

def box17503_14_gram663 : Tree 11 := .split 10 0xa25121a075a1a25121a051a874a1a081a25121a0 8 10 (-83546809029229) box17503_14_gram664 box17503_14_gram665
private theorem box17503_14_gram663_checked : box17503_14_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram661_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram663_run box17503_14_gram663_left_eq box17503_14_gram663_right_eq box17503_14_gram664_checked box17503_14_gram665_checked

def box17503_14_gram661 : Tree 11 := .split 27 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a07451a25121a087a575a154a1a251215091a851a850a8a0818031 1 10 (95875114386181) box17503_14_gram662 box17503_14_gram663
private theorem box17503_14_gram661_checked : box17503_14_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram657_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram661_run box17503_14_gram661_left_eq box17503_14_gram661_right_eq box17503_14_gram662_checked box17503_14_gram663_checked

def box17503_14_gram657 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (188687280159868) box17503_14_gram658 box17503_14_gram661
private theorem box17503_14_gram657_checked : box17503_14_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram643_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram657_run box17503_14_gram657_left_eq box17503_14_gram657_right_eq box17503_14_gram658_checked box17503_14_gram661_checked

def box17503_14_gram643 : Tree 11 := .split 1 0x51a4 8 10 (-89710961707705) box17503_14_gram644 box17503_14_gram657
theorem box17503_14_gram643_checked : box17503_14_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram631_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram643_run box17503_14_gram643_left_eq box17503_14_gram643_right_eq box17503_14_gram644_checked box17503_14_gram657_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
