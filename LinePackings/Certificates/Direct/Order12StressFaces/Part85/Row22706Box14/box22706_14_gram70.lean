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
private def box22706_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram69_left.bind (run row22706Orientation.signs 19 0xb2a6b083b3a2a640b2a66490a64060526540753264903210a2538053a3517351a05121505310))).map Grid.toRows)
private def box22706_14_gram70_run0 : Option (Grid 12) := box22706_14_gram70_run0Rows.map Grid.ofRows
private theorem box22706_14_gram70_run0_eq : (box22706_14_gram69_left.bind (run row22706Orientation.signs 19 0xb2a6b083b3a2a640b2a66490a64060526540753264903210a2538053a3517351a05121505310)) = box22706_14_gram70_run0 := by decide +kernel

private theorem box22706_14_gram70_run : box22706_14_gram69_left.bind (run row22706Orientation.signs 19 0xb2a6b083b3a2a640b2a66490a64060526540753264903210a2538053a3517351a05121505310) = box22706_14_gram70_run0 :=
  box22706_14_gram70_run0_eq

private def box22706_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram70_run0 0 0 4 5 (106863676397313) false).map Grid.toRows)
private def box22706_14_gram70_left : Option (Grid 12) := box22706_14_gram70_leftRows.map Grid.ofRows
private theorem box22706_14_gram70_left_eq : splitChild? row22706Orientation.signs box22706_14_gram70_run0 0 0 4 5 (106863676397313) false = box22706_14_gram70_left := by decide +kernel

private def box22706_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram70_run0 0 0 4 5 (106863676397313) true).map Grid.toRows)
private def box22706_14_gram70_right : Option (Grid 12) := box22706_14_gram70_rightRows.map Grid.ofRows
private theorem box22706_14_gram70_right_eq : splitChild? row22706Orientation.signs box22706_14_gram70_run0 0 0 4 5 (106863676397313) true = box22706_14_gram70_right := by decide +kernel

private def box22706_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram70_left.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0a9406540b29690a3b083b3a2b0a2b9a092a0a940b0a6b29692a390a3a253a351a051b9a0a940a64071a4a754a154a054b0839043b3a2b0a26052435140516540))).map Grid.toRows)
private def box22706_14_gram71_run0 : Option (Grid 12) := box22706_14_gram71_run0Rows.map Grid.ofRows
private theorem box22706_14_gram71_run0_eq : (box22706_14_gram70_left.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0a9406540b29690a3b083b3a2b0a2b9a092a0a940b0a6b29692a390a3a253a351a051b9a0a940a64071a4a754a154a054b0839043b3a2b0a26052435140516540)) = box22706_14_gram71_run0 := by decide +kernel

private def box22706_14_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram71_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0))).map Grid.toRows)
private def box22706_14_gram71_run32 : Option (Grid 12) := box22706_14_gram71_run32Rows.map Grid.ofRows
private theorem box22706_14_gram71_run32_eq : (box22706_14_gram71_run0.bind (run row22706Orientation.signs 32 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0)) = box22706_14_gram71_run32 := by decide +kernel

private def box22706_14_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram71_run32.bind (run row22706Orientation.signs 16 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a2))).map Grid.toRows)
private def box22706_14_gram71_run64 : Option (Grid 12) := box22706_14_gram71_run64Rows.map Grid.ofRows
private theorem box22706_14_gram71_run64_eq : (box22706_14_gram71_run32.bind (run row22706Orientation.signs 16 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a2)) = box22706_14_gram71_run64 := by decide +kernel

private theorem box22706_14_gram71_run : box22706_14_gram70_left.bind (run row22706Orientation.signs 80 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0a9406540b29690a3b083b3a2b0a2b9a092a0a940b0a6b29692a390a3a253a351a051b9a0a940a64071a4a754a154a054b0839043b3a2b0a26052435140516540) = box22706_14_gram71_run64 :=
  run_from_eq row22706Orientation.signs 32 48 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0a9406540b29690a3b083b3a2b0a2b9a092a0a940b0a6b29692a390a3a253a351a051b9a0a940a64071a4a754a154a054b0839043b3a2b0a26052435140516540 box22706_14_gram71_run0_eq (run_from_eq row22706Orientation.signs 32 16 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0 box22706_14_gram71_run32_eq (box22706_14_gram71_run64_eq))

private def box22706_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram71_run64 0 0 0 5 (198005562037428) false).map Grid.toRows)
private def box22706_14_gram71_left : Option (Grid 12) := box22706_14_gram71_leftRows.map Grid.ofRows
private theorem box22706_14_gram71_left_eq : splitChild? row22706Orientation.signs box22706_14_gram71_run64 0 0 0 5 (198005562037428) false = box22706_14_gram71_left := by decide +kernel

private def box22706_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram71_run64 0 0 0 5 (198005562037428) true).map Grid.toRows)
private def box22706_14_gram71_right : Option (Grid 12) := box22706_14_gram71_rightRows.map Grid.ofRows
private theorem box22706_14_gram71_right_eq : splitChild? row22706Orientation.signs box22706_14_gram71_run64 0 0 0 5 (198005562037428) true = box22706_14_gram71_right := by decide +kernel

private def box22706_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram71_left.bind (run row22706Orientation.signs 32 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a94095403210b29671a4a754a05492a390a36193b283b083a25391439043b3a2b1a2b0a26352615275328132b2718271a35173514351a051405132502150b94065405310))).map Grid.toRows)
private def box22706_14_gram72_run0 : Option (Grid 12) := box22706_14_gram72_run0Rows.map Grid.ofRows
private theorem box22706_14_gram72_run0_eq : (box22706_14_gram71_left.bind (run row22706Orientation.signs 32 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a94095403210b29671a4a754a05492a390a36193b283b083a25391439043b3a2b1a2b0a26352615275328132b2718271a35173514351a051405132502150b94065405310)) = box22706_14_gram72_run0 := by decide +kernel

private def box22706_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram72_run0.bind (run row22706Orientation.signs 14 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a9409540))).map Grid.toRows)
private def box22706_14_gram72_run32 : Option (Grid 12) := box22706_14_gram72_run32Rows.map Grid.ofRows
private theorem box22706_14_gram72_run32_eq : (box22706_14_gram72_run0.bind (run row22706Orientation.signs 14 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a9409540)) = box22706_14_gram72_run32 := by decide +kernel

private theorem box22706_14_gram72_run : box22706_14_gram71_left.bind (run row22706Orientation.signs 46 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a94095403210b29671a4a754a05492a390a36193b283b083a25391439043b3a2b1a2b0a26352615275328132b2718271a35173514351a051405132502150b94065405310) = box22706_14_gram72_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a94095403210b29671a4a754a05492a390a36193b283b083a25391439043b3a2b1a2b0a26352615275328132b2718271a35173514351a051405132502150b94065405310 box22706_14_gram72_run0_eq (box22706_14_gram72_run32_eq)

def box22706_14_gram72 : Tree 12 := .close 46 0x21b8b296829692a39853b1a28532813286b182b18271b9a0a94095403210b29671a4a754a05492a390a36193b283b083a25391439043b3a2b1a2b0a26352615275328132b2718271a35173514351a051405132502150b94065405310
private theorem box22706_14_gram72_checked : box22706_14_gram72.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram72_run (by decide +kernel)

private def box22706_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram71_right.bind (run row22706Orientation.signs 32 0x32b8b296829692a3b2839853b3a2853286b182b18271b940a94095403210b29671a4a75492a390a36193b083a25391439043b3a2b1a2b0a263527532a35173514351a0514051b4a032502150b9405310))).map Grid.toRows)
private def box22706_14_gram73_run0 : Option (Grid 12) := box22706_14_gram73_run0Rows.map Grid.ofRows
private theorem box22706_14_gram73_run0_eq : (box22706_14_gram71_right.bind (run row22706Orientation.signs 32 0x32b8b296829692a3b2839853b3a2853286b182b18271b940a94095403210b29671a4a75492a390a36193b083a25391439043b3a2b1a2b0a263527532a35173514351a0514051b4a032502150b9405310)) = box22706_14_gram73_run0 := by decide +kernel

private def box22706_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram73_run0.bind (run row22706Orientation.signs 8 0x32b8b296829692a3b2839853b3a28532))).map Grid.toRows)
private def box22706_14_gram73_run32 : Option (Grid 12) := box22706_14_gram73_run32Rows.map Grid.ofRows
private theorem box22706_14_gram73_run32_eq : (box22706_14_gram73_run0.bind (run row22706Orientation.signs 8 0x32b8b296829692a3b2839853b3a28532)) = box22706_14_gram73_run32 := by decide +kernel

private theorem box22706_14_gram73_run : box22706_14_gram71_right.bind (run row22706Orientation.signs 40 0x32b8b296829692a3b2839853b3a2853286b182b18271b940a94095403210b29671a4a75492a390a36193b083a25391439043b3a2b1a2b0a263527532a35173514351a0514051b4a032502150b9405310) = box22706_14_gram73_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0x32b8b296829692a3b2839853b3a2853286b182b18271b940a94095403210b29671a4a75492a390a36193b083a25391439043b3a2b1a2b0a263527532a35173514351a0514051b4a032502150b9405310 box22706_14_gram73_run0_eq (box22706_14_gram73_run32_eq)

def box22706_14_gram73 : Tree 12 := .close 40 0x32b8b296829692a3b2839853b3a2853286b182b18271b940a94095403210b29671a4a75492a390a36193b083a25391439043b3a2b1a2b0a263527532a35173514351a0514051b4a032502150b9405310
private theorem box22706_14_gram73_checked : box22706_14_gram73.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram73_run (by decide +kernel)

def box22706_14_gram71 : Tree 12 := .split 80 0xb296b083b3a2b1a2b0a26052b781b4a06490b9406540b296b083b3a2b1a2b0a260526490b9406540b296b4a0b940b083b3a2b0a26052b4a092a06540b29690a3b083b3a2b0a26052b9a092a06490a9406540b29690a3b083b3a2b0a26052b9a0a9406540b29690a3b083b3a2b0a2b9a092a0a940b0a6b29692a390a3a253a351a051b9a0a940a64071a4a754a154a054b0839043b3a2b0a26052435140516540 0 5 (198005562037428) box22706_14_gram72 box22706_14_gram73
private theorem box22706_14_gram71_checked : box22706_14_gram71.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram71_run box22706_14_gram71_left_eq box22706_14_gram71_right_eq box22706_14_gram72_checked box22706_14_gram73_checked

private def box22706_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram70_right.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a490a3b083a253b3a2b0a2a351a051b9a092a0a94071a4a754a154a054b083b3a2b0a24051))).map Grid.toRows)
private def box22706_14_gram74_run0 : Option (Grid 12) := box22706_14_gram74_run0Rows.map Grid.ofRows
private theorem box22706_14_gram74_run0_eq : (box22706_14_gram70_right.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a490a3b083a253b3a2b0a2a351a051b9a092a0a94071a4a754a154a054b083b3a2b0a24051)) = box22706_14_gram74_run0 := by decide +kernel

private def box22706_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram74_run0.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0))).map Grid.toRows)
private def box22706_14_gram74_run32 : Option (Grid 12) := box22706_14_gram74_run32Rows.map Grid.ofRows
private theorem box22706_14_gram74_run32_eq : (box22706_14_gram74_run0.bind (run row22706Orientation.signs 32 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0)) = box22706_14_gram74_run32 := by decide +kernel

private def box22706_14_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram74_run32.bind (run row22706Orientation.signs 27 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940))).map Grid.toRows)
private def box22706_14_gram74_run64 : Option (Grid 12) := box22706_14_gram74_run64Rows.map Grid.ofRows
private theorem box22706_14_gram74_run64_eq : (box22706_14_gram74_run32.bind (run row22706Orientation.signs 27 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940)) = box22706_14_gram74_run64 := by decide +kernel

private theorem box22706_14_gram74_run : box22706_14_gram70_right.bind (run row22706Orientation.signs 91 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a490a3b083a253b3a2b0a2a351a051b9a092a0a94071a4a754a154a054b083b3a2b0a24051) = box22706_14_gram74_run64 :=
  run_from_eq row22706Orientation.signs 32 59 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a490a3b083a253b3a2b0a2a351a051b9a092a0a94071a4a754a154a054b083b3a2b0a24051 box22706_14_gram74_run0_eq (run_from_eq row22706Orientation.signs 32 27 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0 box22706_14_gram74_run32_eq (box22706_14_gram74_run64_eq))

private def box22706_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram74_run64 0 0 0 5 (198005562037428) false).map Grid.toRows)
private def box22706_14_gram74_left : Option (Grid 12) := box22706_14_gram74_leftRows.map Grid.ofRows
private theorem box22706_14_gram74_left_eq : splitChild? row22706Orientation.signs box22706_14_gram74_run64 0 0 0 5 (198005562037428) false = box22706_14_gram74_left := by decide +kernel

private def box22706_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram74_run64 0 0 0 5 (198005562037428) true).map Grid.toRows)
private def box22706_14_gram74_right : Option (Grid 12) := box22706_14_gram74_rightRows.map Grid.ofRows
private theorem box22706_14_gram74_right_eq : splitChild? row22706Orientation.signs box22706_14_gram74_run64 0 0 0 5 (198005562037428) true = box22706_14_gram74_right := by decide +kernel

private def box22706_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram74_left.bind (run row22706Orientation.signs 29 0x1083805381b2b1a2b172853282b1b27182713210b296b1a571a4a75492a3a253b1a27532813282b1b7818271a351735132502150b940b5405310))).map Grid.toRows)
private def box22706_14_gram75_run0 : Option (Grid 12) := box22706_14_gram75_run0Rows.map Grid.ofRows
private theorem box22706_14_gram75_run0_eq : (box22706_14_gram74_left.bind (run row22706Orientation.signs 29 0x1083805381b2b1a2b172853282b1b27182713210b296b1a571a4a75492a3a253b1a27532813282b1b7818271a351735132502150b940b5405310)) = box22706_14_gram75_run0 := by decide +kernel

private theorem box22706_14_gram75_run : box22706_14_gram74_left.bind (run row22706Orientation.signs 29 0x1083805381b2b1a2b172853282b1b27182713210b296b1a571a4a75492a3a253b1a27532813282b1b7818271a351735132502150b940b5405310) = box22706_14_gram75_run0 :=
  box22706_14_gram75_run0_eq

def box22706_14_gram75 : Tree 12 := .close 29 0x1083805381b2b1a2b172853282b1b27182713210b296b1a571a4a75492a3a253b1a27532813282b1b7818271a351735132502150b940b5405310
private theorem box22706_14_gram75_checked : box22706_14_gram75.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram75_run (by decide +kernel)

private def box22706_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram74_right.bind (run row22706Orientation.signs 28 0x218381b2b1a2b18282b1b27182713210b29671a4a75492a3a253b1a2b1727532813282b1b781b2718271a3517351732132502150b9405310))).map Grid.toRows)
private def box22706_14_gram76_run0 : Option (Grid 12) := box22706_14_gram76_run0Rows.map Grid.ofRows
private theorem box22706_14_gram76_run0_eq : (box22706_14_gram74_right.bind (run row22706Orientation.signs 28 0x218381b2b1a2b18282b1b27182713210b29671a4a75492a3a253b1a2b1727532813282b1b781b2718271a3517351732132502150b9405310)) = box22706_14_gram76_run0 := by decide +kernel

private theorem box22706_14_gram76_run : box22706_14_gram74_right.bind (run row22706Orientation.signs 28 0x218381b2b1a2b18282b1b27182713210b29671a4a75492a3a253b1a2b1727532813282b1b781b2718271a3517351732132502150b9405310) = box22706_14_gram76_run0 :=
  box22706_14_gram76_run0_eq

def box22706_14_gram76 : Tree 12 := .close 28 0x218381b2b1a2b18282b1b27182713210b29671a4a75492a3a253b1a2b1727532813282b1b781b2718271a3517351732132502150b9405310
private theorem box22706_14_gram76_checked : box22706_14_gram76.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram76_run (by decide +kernel)

def box22706_14_gram74 : Tree 12 := .split 91 0xb296b1a5b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b271b4a0b940b540b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b072b781b4a0b940b296b083b3a2b1a2b0a2b4a0b940b296b083b3a2b0a2b4a0b940b296b083b3a2b0a2b9a0b4a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a0b296b083b3a2b0a2b9a092a0a940b29670a490a3b083a253b3a2b0a2a351a051b9a092a0a94071a4a754a154a054b083b3a2b0a24051 0 5 (198005562037428) box22706_14_gram75 box22706_14_gram76
private theorem box22706_14_gram74_checked : box22706_14_gram74.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram74_run box22706_14_gram74_left_eq box22706_14_gram74_right_eq box22706_14_gram75_checked box22706_14_gram76_checked

def box22706_14_gram70 : Tree 12 := .split 19 0xb2a6b083b3a2a640b2a66490a64060526540753264903210a2538053a3517351a05121505310 4 5 (106863676397313) box22706_14_gram71 box22706_14_gram74
theorem box22706_14_gram70_checked : box22706_14_gram70.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram70_run box22706_14_gram70_left_eq box22706_14_gram70_right_eq box22706_14_gram71_checked box22706_14_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
