module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.Bounds

/-! # Gram checks for row 22706 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram53_left.bind (run row22706Orientation.signs 5 0x807370a4a051a7544051))).map Grid.toRows)
private def box22706_14_gram54_run0 : Option (Grid 12) := box22706_14_gram54_run0Rows.map Grid.ofRows
private theorem box22706_14_gram54_run0_eq : (box22706_14_gram53_left.bind (run row22706Orientation.signs 5 0x807370a4a051a7544051)) = box22706_14_gram54_run0 := by decide +kernel

private theorem box22706_14_gram54_run : box22706_14_gram53_left.bind (run row22706Orientation.signs 5 0x807370a4a051a7544051) = box22706_14_gram54_run0 :=
  box22706_14_gram54_run0_eq

private def box22706_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram54_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
private def box22706_14_gram54_left : Option (Grid 12) := box22706_14_gram54_leftRows.map Grid.ofRows
private theorem box22706_14_gram54_left_eq : splitChild? row22706Orientation.signs box22706_14_gram54_run0 0 0 0 5 (201780181939121) false = box22706_14_gram54_left := by decide +kernel

private def box22706_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram54_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
private def box22706_14_gram54_right : Option (Grid 12) := box22706_14_gram54_rightRows.map Grid.ofRows
private theorem box22706_14_gram54_right_eq : splitChild? row22706Orientation.signs box22706_14_gram54_run0 0 0 0 5 (201780181939121) true = box22706_14_gram54_right := by decide +kernel

private def box22706_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram54_left.bind (run row22706Orientation.signs 7 0x6490605265406490a054a2535310))).map Grid.toRows)
private def box22706_14_gram55_run0 : Option (Grid 12) := box22706_14_gram55_run0Rows.map Grid.ofRows
private theorem box22706_14_gram55_run0_eq : (box22706_14_gram54_left.bind (run row22706Orientation.signs 7 0x6490605265406490a054a2535310)) = box22706_14_gram55_run0 := by decide +kernel

private theorem box22706_14_gram55_run : box22706_14_gram54_left.bind (run row22706Orientation.signs 7 0x6490605265406490a054a2535310) = box22706_14_gram55_run0 :=
  box22706_14_gram55_run0_eq

private def box22706_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram55_run0 0 0 4 5 (96977522055094) false).map Grid.toRows)
private def box22706_14_gram55_left : Option (Grid 12) := box22706_14_gram55_leftRows.map Grid.ofRows
private theorem box22706_14_gram55_left_eq : splitChild? row22706Orientation.signs box22706_14_gram55_run0 0 0 4 5 (96977522055094) false = box22706_14_gram55_left := by decide +kernel

private def box22706_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram55_run0 0 0 4 5 (96977522055094) true).map Grid.toRows)
private def box22706_14_gram55_right : Option (Grid 12) := box22706_14_gram55_rightRows.map Grid.ofRows
private theorem box22706_14_gram55_right_eq : splitChild? row22706Orientation.signs box22706_14_gram55_run0 0 0 4 5 (96977522055094) true = box22706_14_gram55_right := by decide +kernel

private def box22706_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram55_left.bind (run row22706Orientation.signs 28 0xa940b29692a390a3b9a2a940b29692a390a3a253b9a2b296b9a292a032a0a94092a390a3a253a051a341a940b2a6a154a05443514051a640))).map Grid.toRows)
private def box22706_14_gram56_run0 : Option (Grid 12) := box22706_14_gram56_run0Rows.map Grid.ofRows
private theorem box22706_14_gram56_run0_eq : (box22706_14_gram55_left.bind (run row22706Orientation.signs 28 0xa940b29692a390a3b9a2a940b29692a390a3a253b9a2b296b9a292a032a0a94092a390a3a253a051a341a940b2a6a154a05443514051a640)) = box22706_14_gram56_run0 := by decide +kernel

private theorem box22706_14_gram56_run : box22706_14_gram55_left.bind (run row22706Orientation.signs 28 0xa940b29692a390a3b9a2a940b29692a390a3a253b9a2b296b9a292a032a0a94092a390a3a253a051a341a940b2a6a154a05443514051a640) = box22706_14_gram56_run0 :=
  box22706_14_gram56_run0_eq

private def box22706_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram56_run0 0 0 0 5 (198005562037428) false).map Grid.toRows)
private def box22706_14_gram56_left : Option (Grid 12) := box22706_14_gram56_leftRows.map Grid.ofRows
private theorem box22706_14_gram56_left_eq : splitChild? row22706Orientation.signs box22706_14_gram56_run0 0 0 0 5 (198005562037428) false = box22706_14_gram56_left := by decide +kernel

private def box22706_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram56_run0 0 0 0 5 (198005562037428) true).map Grid.toRows)
private def box22706_14_gram56_right : Option (Grid 12) := box22706_14_gram56_rightRows.map Grid.ofRows
private theorem box22706_14_gram56_right_eq : splitChild? row22706Orientation.signs box22706_14_gram56_run0 0 0 0 5 (198005562037428) true = box22706_14_gram56_right := by decide +kernel

private def box22706_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram56_left.bind (run row22706Orientation.signs 22 0x21b8b29692a3b9a281328271a9403210b29671a4a75492a390a3a253b9a2b1a27532a3517351a05121505310))).map Grid.toRows)
private def box22706_14_gram57_run0 : Option (Grid 12) := box22706_14_gram57_run0Rows.map Grid.ofRows
private theorem box22706_14_gram57_run0_eq : (box22706_14_gram56_left.bind (run row22706Orientation.signs 22 0x21b8b29692a3b9a281328271a9403210b29671a4a75492a390a3a253b9a2b1a27532a3517351a05121505310)) = box22706_14_gram57_run0 := by decide +kernel

private theorem box22706_14_gram57_run : box22706_14_gram56_left.bind (run row22706Orientation.signs 22 0x21b8b29692a3b9a281328271a9403210b29671a4a75492a390a3a253b9a2b1a27532a3517351a05121505310) = box22706_14_gram57_run0 :=
  box22706_14_gram57_run0_eq

def box22706_14_gram57 : Tree 12 := .close 22 0x21b8b29692a3b9a281328271a9403210b29671a4a75492a390a3a253b9a2b1a27532a3517351a05121505310
private theorem box22706_14_gram57_checked : box22706_14_gram57.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram57_run (by decide +kernel)

private def box22706_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram56_right.bind (run row22706Orientation.signs 27 0x21b8b29692a3a253b9a2813282b18271a9403210b29671a4a754a05492a390a3a253b9a2b1a27532a3517351a0514051325021505310))).map Grid.toRows)
private def box22706_14_gram58_run0 : Option (Grid 12) := box22706_14_gram58_run0Rows.map Grid.ofRows
private theorem box22706_14_gram58_run0_eq : (box22706_14_gram56_right.bind (run row22706Orientation.signs 27 0x21b8b29692a3a253b9a2813282b18271a9403210b29671a4a754a05492a390a3a253b9a2b1a27532a3517351a0514051325021505310)) = box22706_14_gram58_run0 := by decide +kernel

private theorem box22706_14_gram58_run : box22706_14_gram56_right.bind (run row22706Orientation.signs 27 0x21b8b29692a3a253b9a2813282b18271a9403210b29671a4a754a05492a390a3a253b9a2b1a27532a3517351a0514051325021505310) = box22706_14_gram58_run0 :=
  box22706_14_gram58_run0_eq

def box22706_14_gram58 : Tree 12 := .close 27 0x21b8b29692a3a253b9a2813282b18271a9403210b29671a4a754a05492a390a3a253b9a2b1a27532a3517351a0514051325021505310
private theorem box22706_14_gram58_checked : box22706_14_gram58.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram58_run (by decide +kernel)

def box22706_14_gram56 : Tree 12 := .split 28 0xa940b29692a390a3b9a2a940b29692a390a3a253b9a2b296b9a292a032a0a94092a390a3a253a051a341a940b2a6a154a05443514051a640 0 5 (198005562037428) box22706_14_gram57 box22706_14_gram58
private theorem box22706_14_gram56_checked : box22706_14_gram56.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram56_run box22706_14_gram56_left_eq box22706_14_gram56_right_eq box22706_14_gram57_checked box22706_14_gram58_checked

private def box22706_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram55_right.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0a940b29690a3b083b9a2b3a2b0a232a0b29671a4a75492a3b083a253b9a2b3a292a032a0a940b2a692a390a3a253a351a051a341a940a640a154a05443514051))).map Grid.toRows)
private def box22706_14_gram59_run0 : Option (Grid 12) := box22706_14_gram59_run0Rows.map Grid.ofRows
private theorem box22706_14_gram59_run0_eq : (box22706_14_gram55_right.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0a940b29690a3b083b9a2b3a2b0a232a0b29671a4a75492a3b083a253b9a2b3a292a032a0a940b2a692a390a3a253a351a051a341a940a640a154a05443514051)) = box22706_14_gram59_run0 := by decide +kernel

private def box22706_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram59_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0))).map Grid.toRows)
private def box22706_14_gram59_run32 : Option (Grid 12) := box22706_14_gram59_run32Rows.map Grid.ofRows
private theorem box22706_14_gram59_run32_eq : (box22706_14_gram59_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0)) = box22706_14_gram59_run32 := by decide +kernel

private def box22706_14_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram59_run32.bind (run row22706Orientation.signs 27 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b296))).map Grid.toRows)
private def box22706_14_gram59_run64 : Option (Grid 12) := box22706_14_gram59_run64Rows.map Grid.ofRows
private theorem box22706_14_gram59_run64_eq : (box22706_14_gram59_run32.bind (run row22706Orientation.signs 27 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b296)) = box22706_14_gram59_run64 := by decide +kernel

private theorem box22706_14_gram59_run : box22706_14_gram55_right.bind (run row22706Orientation.signs 91 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0a940b29690a3b083b9a2b3a2b0a232a0b29671a4a75492a3b083a253b9a2b3a292a032a0a940b2a692a390a3a253a351a051a341a940a640a154a05443514051) = box22706_14_gram59_run64 :=
  run_from_eq row22706Orientation.signs 32 59 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0a940b29690a3b083b9a2b3a2b0a232a0b29671a4a75492a3b083a253b9a2b3a292a032a0a940b2a692a390a3a253a351a051a341a940a640a154a05443514051 box22706_14_gram59_run0_eq (run_from_eq row22706Orientation.signs 32 27 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0 box22706_14_gram59_run32_eq (box22706_14_gram59_run64_eq))

private def box22706_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram59_run64 0 0 0 5 (198005562037428) false).map Grid.toRows)
private def box22706_14_gram59_left : Option (Grid 12) := box22706_14_gram59_leftRows.map Grid.ofRows
private theorem box22706_14_gram59_left_eq : splitChild? row22706Orientation.signs box22706_14_gram59_run64 0 0 0 5 (198005562037428) false = box22706_14_gram59_left := by decide +kernel

private def box22706_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram59_run64 0 0 0 5 (198005562037428) true).map Grid.toRows)
private def box22706_14_gram59_right : Option (Grid 12) := box22706_14_gram59_rightRows.map Grid.ofRows
private theorem box22706_14_gram59_right_eq : splitChild? row22706Orientation.signs box22706_14_gram59_run64 0 0 0 5 (198005562037428) true = box22706_14_gram59_right := by decide +kernel

private def box22706_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram59_left.bind (run row22706Orientation.signs 24 0x21b8b29692a3b1a2813282b18271b9a0a9403210b29692a390a3b083a253b3a2b1a2b0a2a351a0514051325021505310))).map Grid.toRows)
private def box22706_14_gram60_run0 : Option (Grid 12) := box22706_14_gram60_run0Rows.map Grid.ofRows
private theorem box22706_14_gram60_run0_eq : (box22706_14_gram59_left.bind (run row22706Orientation.signs 24 0x21b8b29692a3b1a2813282b18271b9a0a9403210b29692a390a3b083a253b3a2b1a2b0a2a351a0514051325021505310)) = box22706_14_gram60_run0 := by decide +kernel

private theorem box22706_14_gram60_run : box22706_14_gram59_left.bind (run row22706Orientation.signs 24 0x21b8b29692a3b1a2813282b18271b9a0a9403210b29692a390a3b083a253b3a2b1a2b0a2a351a0514051325021505310) = box22706_14_gram60_run0 :=
  box22706_14_gram60_run0_eq

def box22706_14_gram60 : Tree 12 := .close 24 0x21b8b29692a3b1a2813282b18271b9a0a9403210b29692a390a3b083a253b3a2b1a2b0a2a351a0514051325021505310
private theorem box22706_14_gram60_checked : box22706_14_gram60.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram60_run (by decide +kernel)

private def box22706_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram59_right.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a94095403210b29671a4a754a05492a390a36193b083a2539143b3a2b1a2b0a26352615275328132b7818271a35173514351a0514051b4a032502150b94065405310))).map Grid.toRows)
private def box22706_14_gram61_run0 : Option (Grid 12) := box22706_14_gram61_run0Rows.map Grid.ofRows
private theorem box22706_14_gram61_run0_eq : (box22706_14_gram59_right.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a94095403210b29671a4a754a05492a390a36193b083a2539143b3a2b1a2b0a26352615275328132b7818271a35173514351a0514051b4a032502150b94065405310)) = box22706_14_gram61_run0 := by decide +kernel

private def box22706_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram61_run0.bind (run row22706Orientation.signs 21 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a940))).map Grid.toRows)
private def box22706_14_gram61_run32 : Option (Grid 12) := box22706_14_gram61_run32Rows.map Grid.ofRows
private theorem box22706_14_gram61_run32_eq : (box22706_14_gram61_run0.bind (run row22706Orientation.signs 21 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a940)) = box22706_14_gram61_run32 := by decide +kernel

private theorem box22706_14_gram61_run : box22706_14_gram59_right.bind (run row22706Orientation.signs 53 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a94095403210b29671a4a754a05492a390a36193b083a2539143b3a2b1a2b0a26352615275328132b7818271a35173514351a0514051b4a032502150b94065405310) = box22706_14_gram61_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a94095403210b29671a4a754a05492a390a36193b083a2539143b3a2b1a2b0a26352615275328132b7818271a35173514351a0514051b4a032502150b94065405310 box22706_14_gram61_run0_eq (box22706_14_gram61_run32_eq)

def box22706_14_gram61 : Tree 12 := .close 53 0x21b8b187b296829671a4a75492a39853a253b1a285327532813286b182b1b2718271b7217321b940a94095403210b29671a4a754a05492a390a36193b083a2539143b3a2b1a2b0a26352615275328132b7818271a35173514351a0514051b4a032502150b94065405310
private theorem box22706_14_gram61_checked : box22706_14_gram61.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram61_run (by decide +kernel)

def box22706_14_gram59 : Tree 12 := .split 91 0xb296b083b3a2b1a2b0a26052b4a0b9406540b296b083b3a2b0a26052b4a092a0b940b29690a3b083b3a2b0a2b4a092a0b940a940b29690a3b083b3a2b0a2b4a092a06490b940a9406540b29690a3b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a092a0a940b29690a3b083b3a2b0a2b9a092a0a940b29690a3b083b9a2b3a2b0a232a0b29671a4a75492a3b083a253b9a2b3a292a032a0a940b2a692a390a3a253a351a051a341a940a640a154a05443514051 0 5 (198005562037428) box22706_14_gram60 box22706_14_gram61
private theorem box22706_14_gram59_checked : box22706_14_gram59.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram59_run box22706_14_gram59_left_eq box22706_14_gram59_right_eq box22706_14_gram60_checked box22706_14_gram61_checked

def box22706_14_gram55 : Tree 12 := .split 7 0x6490605265406490a054a2535310 4 5 (96977522055094) box22706_14_gram56 box22706_14_gram59
private theorem box22706_14_gram55_checked : box22706_14_gram55.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram55_run box22706_14_gram55_left_eq box22706_14_gram55_right_eq box22706_14_gram56_checked box22706_14_gram59_checked

private def box22706_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram54_right.bind (run row22706Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box22706_14_gram62_run0 : Option (Grid 12) := box22706_14_gram62_run0Rows.map Grid.ofRows
private theorem box22706_14_gram62_run0_eq : (box22706_14_gram54_right.bind (run row22706Orientation.signs 2 0x21505310)) = box22706_14_gram62_run0 := by decide +kernel

private theorem box22706_14_gram62_run : box22706_14_gram54_right.bind (run row22706Orientation.signs 2 0x21505310) = box22706_14_gram62_run0 :=
  box22706_14_gram62_run0_eq

private def box22706_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram62_run0 0 0 4 5 (96977522055094) false).map Grid.toRows)
private def box22706_14_gram62_left : Option (Grid 12) := box22706_14_gram62_leftRows.map Grid.ofRows
private theorem box22706_14_gram62_left_eq : splitChild? row22706Orientation.signs box22706_14_gram62_run0 0 0 4 5 (96977522055094) false = box22706_14_gram62_left := by decide +kernel

private def box22706_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram62_run0 0 0 4 5 (96977522055094) true).map Grid.toRows)
private def box22706_14_gram62_right : Option (Grid 12) := box22706_14_gram62_rightRows.map Grid.ofRows
private theorem box22706_14_gram62_right_eq : splitChild? row22706Orientation.signs box22706_14_gram62_run0 0 0 4 5 (96977522055094) true = box22706_14_gram62_right := by decide +kernel

private def box22706_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram62_left.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940b29690a3b9a2a940b296b9a2b29692a390a3b9a2b296a253b9a292a032a0a940b2a692a390a3a253a351a051a64071a4a754a154a05491439043435140516490))).map Grid.toRows)
private def box22706_14_gram63_run0 : Option (Grid 12) := box22706_14_gram63_run0Rows.map Grid.ofRows
private theorem box22706_14_gram63_run0_eq : (box22706_14_gram62_left.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940b29690a3b9a2a940b296b9a2b29692a390a3b9a2b296a253b9a292a032a0a940b2a692a390a3a253a351a051a64071a4a754a154a05491439043435140516490)) = box22706_14_gram63_run0 := by decide +kernel

private def box22706_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram63_run0.bind (run row22706Orientation.signs 14 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940))).map Grid.toRows)
private def box22706_14_gram63_run32 : Option (Grid 12) := box22706_14_gram63_run32Rows.map Grid.ofRows
private theorem box22706_14_gram63_run32_eq : (box22706_14_gram63_run0.bind (run row22706Orientation.signs 14 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940)) = box22706_14_gram63_run32 := by decide +kernel

private theorem box22706_14_gram63_run : box22706_14_gram62_left.bind (run row22706Orientation.signs 46 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940b29690a3b9a2a940b296b9a2b29692a390a3b9a2b296a253b9a292a032a0a940b2a692a390a3a253a351a051a64071a4a754a154a05491439043435140516490) = box22706_14_gram63_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940b29690a3b9a2a940b296b9a2b29692a390a3b9a2b296a253b9a292a032a0a940b2a692a390a3a253a351a051a64071a4a754a154a05491439043435140516490 box22706_14_gram63_run0_eq (box22706_14_gram63_run32_eq)

private def box22706_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram63_run32 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22706_14_gram63_left : Option (Grid 12) := box22706_14_gram63_leftRows.map Grid.ofRows
private theorem box22706_14_gram63_left_eq : splitChild? row22706Orientation.signs box22706_14_gram63_run32 0 0 0 5 (205554801840813) false = box22706_14_gram63_left := by decide +kernel

private def box22706_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram63_run32 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22706_14_gram63_right : Option (Grid 12) := box22706_14_gram63_rightRows.map Grid.ofRows
private theorem box22706_14_gram63_right_eq : splitChild? row22706Orientation.signs box22706_14_gram63_run32 0 0 0 5 (205554801840813) true = box22706_14_gram63_right := by decide +kernel

private def box22706_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram63_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3b9a2b1a2813282b1b2718271a940b29671a4a75492a390a3a253b9a2b1a27532b2717321a9403210a05492a390a3a351a0514051325021505310))).map Grid.toRows)
private def box22706_14_gram64_run0 : Option (Grid 12) := box22706_14_gram64_run0Rows.map Grid.ofRows
private theorem box22706_14_gram64_run0_eq : (box22706_14_gram63_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3b9a2b1a2813282b1b2718271a940b29671a4a75492a390a3a253b9a2b1a27532b2717321a9403210a05492a390a3a351a0514051325021505310)) = box22706_14_gram64_run0 := by decide +kernel

private theorem box22706_14_gram64_run : box22706_14_gram63_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3b9a2b1a2813282b1b2718271a940b29671a4a75492a390a3a253b9a2b1a27532b2717321a9403210a05492a390a3a351a0514051325021505310) = box22706_14_gram64_run0 :=
  box22706_14_gram64_run0_eq

def box22706_14_gram64 : Tree 12 := .close 32 0x21b8b29692a3b9a2b1a2813282b1b2718271a940b29671a4a75492a390a3a253b9a2b1a27532b2717321a9403210a05492a390a3a351a0514051325021505310
private theorem box22706_14_gram64_checked : box22706_14_gram64.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram64_run (by decide +kernel)

private def box22706_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram63_right.bind (run row22706Orientation.signs 32 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b271827192a0a94095403210b29671a4a754a05492a390a36193a253954391439043b9a2b1a2635261527532b781b271a3514351a0514051923173213250215065405310))).map Grid.toRows)
private def box22706_14_gram65_run0 : Option (Grid 12) := box22706_14_gram65_run0Rows.map Grid.ofRows
private theorem box22706_14_gram65_run0_eq : (box22706_14_gram63_right.bind (run row22706Orientation.signs 32 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b271827192a0a94095403210b29671a4a754a05492a390a36193a253954391439043b9a2b1a2635261527532b781b271a3514351a0514051923173213250215065405310)) = box22706_14_gram65_run0 := by decide +kernel

private def box22706_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram65_run0.bind (run row22706Orientation.signs 15 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b2718271))).map Grid.toRows)
private def box22706_14_gram65_run32 : Option (Grid 12) := box22706_14_gram65_run32Rows.map Grid.ofRows
private theorem box22706_14_gram65_run32_eq : (box22706_14_gram65_run0.bind (run row22706Orientation.signs 15 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b2718271)) = box22706_14_gram65_run32 := by decide +kernel

private theorem box22706_14_gram65_run : box22706_14_gram63_right.bind (run row22706Orientation.signs 47 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b271827192a0a94095403210b29671a4a754a05492a390a36193a253954391439043b9a2b1a2635261527532b781b271a3514351a0514051923173213250215065405310) = box22706_14_gram65_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b271827192a0a94095403210b29671a4a754a05492a390a36193a253954391439043b9a2b1a2635261527532b781b271a3514351a0514051923173213250215065405310 box22706_14_gram65_run0_eq (box22706_14_gram65_run32_eq)

def box22706_14_gram65 : Tree 12 := .close 47 0x521021b8b296829692a39853a253b9a2b1a28532813286b182b1b271827192a0a94095403210b29671a4a754a05492a390a36193a253954391439043b9a2b1a2635261527532b781b271a3514351a0514051923173213250215065405310
private theorem box22706_14_gram65_checked : box22706_14_gram65.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram65_run (by decide +kernel)

def box22706_14_gram63 : Tree 12 := .split 46 0xb296b9a2b1a2b781b296b9a2b1a260526540b29692a3b9a26490a940b29690a3b9a2a940b296b9a2b29692a390a3b9a2b296a253b9a292a032a0a940b2a692a390a3a253a351a051a64071a4a754a154a05491439043435140516490 0 5 (205554801840813) box22706_14_gram64 box22706_14_gram65
private theorem box22706_14_gram63_checked : box22706_14_gram63.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram63_run box22706_14_gram63_left_eq box22706_14_gram63_right_eq box22706_14_gram64_checked box22706_14_gram65_checked

private def box22706_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram62_right.bind (run row22706Orientation.signs 32 0xb296b9a260526540b296b9a2605264906540b296b9a26052b296b9a26540b296b9a271a4a75492a3a253753292a032a06490a940b2a690a3a253a351a051a640a154a05491439043435140516490))).map Grid.toRows)
private def box22706_14_gram66_run0 : Option (Grid 12) := box22706_14_gram66_run0Rows.map Grid.ofRows
private theorem box22706_14_gram66_run0_eq : (box22706_14_gram62_right.bind (run row22706Orientation.signs 32 0xb296b9a260526540b296b9a2605264906540b296b9a26052b296b9a26540b296b9a271a4a75492a3a253753292a032a06490a940b2a690a3a253a351a051a640a154a05491439043435140516490)) = box22706_14_gram66_run0 := by decide +kernel

private def box22706_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram66_run0.bind (run row22706Orientation.signs 7 0xb296b9a260526540b296b9a26052))).map Grid.toRows)
private def box22706_14_gram66_run32 : Option (Grid 12) := box22706_14_gram66_run32Rows.map Grid.ofRows
private theorem box22706_14_gram66_run32_eq : (box22706_14_gram66_run0.bind (run row22706Orientation.signs 7 0xb296b9a260526540b296b9a26052)) = box22706_14_gram66_run32 := by decide +kernel

private theorem box22706_14_gram66_run : box22706_14_gram62_right.bind (run row22706Orientation.signs 39 0xb296b9a260526540b296b9a2605264906540b296b9a26052b296b9a26540b296b9a271a4a75492a3a253753292a032a06490a940b2a690a3a253a351a051a640a154a05491439043435140516490) = box22706_14_gram66_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0xb296b9a260526540b296b9a2605264906540b296b9a26052b296b9a26540b296b9a271a4a75492a3a253753292a032a06490a940b2a690a3a253a351a051a640a154a05491439043435140516490 box22706_14_gram66_run0_eq (box22706_14_gram66_run32_eq)

private def box22706_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram66_run32 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22706_14_gram66_left : Option (Grid 12) := box22706_14_gram66_leftRows.map Grid.ofRows
private theorem box22706_14_gram66_left_eq : splitChild? row22706Orientation.signs box22706_14_gram66_run32 0 0 0 5 (205554801840813) false = box22706_14_gram66_left := by decide +kernel

private def box22706_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram66_run32 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22706_14_gram66_right : Option (Grid 12) := box22706_14_gram66_rightRows.map Grid.ofRows
private theorem box22706_14_gram66_right_eq : splitChild? row22706Orientation.signs box22706_14_gram66_run32 0 0 0 5 (205554801840813) true = box22706_14_gram66_right := by decide +kernel

private def box22706_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram66_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b9a2b1a2813282b1b2718271b721b29671a4a754b9a2b1a27532b781b29692a3b283a253b9a2b3a2b1a2732192a0a9403210b296a05492a390a3a2539043b9a28271a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_14_gram67_run0 : Option (Grid 12) := box22706_14_gram67_run0Rows.map Grid.ofRows
private theorem box22706_14_gram67_run0_eq : (box22706_14_gram66_left.bind (run row22706Orientation.signs 32 0x21b8b187b296b9a2b1a2813282b1b2718271b721b29671a4a754b9a2b1a27532b781b29692a3b283a253b9a2b3a2b1a2732192a0a9403210b296a05492a390a3a2539043b9a28271a3514351a0514051325021505310)) = box22706_14_gram67_run0 := by decide +kernel

private def box22706_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram67_run0.bind (run row22706Orientation.signs 11 0x21b8b187b296b9a2b1a2813282b1b2718271b721b296))).map Grid.toRows)
private def box22706_14_gram67_run32 : Option (Grid 12) := box22706_14_gram67_run32Rows.map Grid.ofRows
private theorem box22706_14_gram67_run32_eq : (box22706_14_gram67_run0.bind (run row22706Orientation.signs 11 0x21b8b187b296b9a2b1a2813282b1b2718271b721b296)) = box22706_14_gram67_run32 := by decide +kernel

private theorem box22706_14_gram67_run : box22706_14_gram66_left.bind (run row22706Orientation.signs 43 0x21b8b187b296b9a2b1a2813282b1b2718271b721b29671a4a754b9a2b1a27532b781b29692a3b283a253b9a2b3a2b1a2732192a0a9403210b296a05492a390a3a2539043b9a28271a3514351a0514051325021505310) = box22706_14_gram67_run32 :=
  run_from_eq row22706Orientation.signs 32 11 0x21b8b187b296b9a2b1a2813282b1b2718271b721b29671a4a754b9a2b1a27532b781b29692a3b283a253b9a2b3a2b1a2732192a0a9403210b296a05492a390a3a2539043b9a28271a3514351a0514051325021505310 box22706_14_gram67_run0_eq (box22706_14_gram67_run32_eq)

def box22706_14_gram67 : Tree 12 := .close 43 0x21b8b187b296b9a2b1a2813282b1b2718271b721b29671a4a754b9a2b1a27532b781b29692a3b283a253b9a2b3a2b1a2732192a0a9403210b296a05492a390a3a2539043b9a28271a3514351a0514051325021505310
private theorem box22706_14_gram67_checked : box22706_14_gram67.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram67_run (by decide +kernel)

private def box22706_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram66_right.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a940954065403210b29671a4a754a05492a390a36193b283a253954391439043b9a2b3a2b1a263526152605275328271a3514351a0514051923173213250215065405310))).map Grid.toRows)
private def box22706_14_gram68_run0 : Option (Grid 12) := box22706_14_gram68_run0Rows.map Grid.ofRows
private theorem box22706_14_gram68_run0_eq : (box22706_14_gram66_right.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a940954065403210b29671a4a754a05492a390a36193b283a253954391439043b9a2b3a2b1a263526152605275328271a3514351a0514051923173213250215065405310)) = box22706_14_gram68_run0 := by decide +kernel

private def box22706_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram68_run0.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a9409540))).map Grid.toRows)
private def box22706_14_gram68_run32 : Option (Grid 12) := box22706_14_gram68_run32Rows.map Grid.ofRows
private theorem box22706_14_gram68_run32_eq : (box22706_14_gram68_run0.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a9409540)) = box22706_14_gram68_run32 := by decide +kernel

private def box22706_14_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram68_run32.bind (run row22706Orientation.signs 13 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1))).map Grid.toRows)
private def box22706_14_gram68_run64 : Option (Grid 12) := box22706_14_gram68_run64Rows.map Grid.ofRows
private theorem box22706_14_gram68_run64_eq : (box22706_14_gram68_run32.bind (run row22706Orientation.signs 13 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1)) = box22706_14_gram68_run64 := by decide +kernel

private theorem box22706_14_gram68_run : box22706_14_gram66_right.bind (run row22706Orientation.signs 77 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a940954065403210b29671a4a754a05492a390a36193b283a253954391439043b9a2b3a2b1a263526152605275328271a3514351a0514051923173213250215065405310) = box22706_14_gram68_run64 :=
  run_from_eq row22706Orientation.signs 32 45 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a940954065403210b29671a4a754a05492a390a36193b283a253954391439043b9a2b3a2b1a263526152605275328271a3514351a0514051923173213250215065405310 box22706_14_gram68_run0_eq (run_from_eq row22706Orientation.signs 32 13 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a9409540 box22706_14_gram68_run32_eq (box22706_14_gram68_run64_eq))

def box22706_14_gram68 : Tree 12 := .close 77 0x21b8b187b296829671a4a7549853b9a2b1a285327532813286b1b27182717351b721732192a0a9409540b296829671a4a75492a390a361939853a253b9a2b1a2617263528532753286b176b1b78182717351732192a0a940954065403210b29671a4a754a05492a390a36193b283a253954391439043b9a2b3a2b1a263526152605275328271a3514351a0514051923173213250215065405310
private theorem box22706_14_gram68_checked : box22706_14_gram68.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram68_run (by decide +kernel)

def box22706_14_gram66 : Tree 12 := .split 39 0xb296b9a260526540b296b9a2605264906540b296b9a26052b296b9a26540b296b9a271a4a75492a3a253753292a032a06490a940b2a690a3a253a351a051a640a154a05491439043435140516490 0 5 (205554801840813) box22706_14_gram67 box22706_14_gram68
private theorem box22706_14_gram66_checked : box22706_14_gram66.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram66_run box22706_14_gram66_left_eq box22706_14_gram66_right_eq box22706_14_gram67_checked box22706_14_gram68_checked

def box22706_14_gram62 : Tree 12 := .split 2 0x21505310 4 5 (96977522055094) box22706_14_gram63 box22706_14_gram66
private theorem box22706_14_gram62_checked : box22706_14_gram62.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram62_run box22706_14_gram62_left_eq box22706_14_gram62_right_eq box22706_14_gram63_checked box22706_14_gram66_checked

def box22706_14_gram54 : Tree 12 := .split 5 0x807370a4a051a7544051 0 5 (201780181939121) box22706_14_gram55 box22706_14_gram62
theorem box22706_14_gram54_checked : box22706_14_gram54.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram54_run box22706_14_gram54_left_eq box22706_14_gram54_right_eq box22706_14_gram55_checked box22706_14_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
