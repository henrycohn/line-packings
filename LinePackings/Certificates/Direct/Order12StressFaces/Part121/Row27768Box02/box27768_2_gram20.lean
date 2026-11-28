module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.Bounds

/-! # Gram checks for row 27768 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_2_gram20_run : box27768_2_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_2_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_2_gram0_right

private def box27768_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram0_right 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box27768_2_gram20_left : Option (Grid 12) := box27768_2_gram20_leftRows.map Grid.ofRows
private theorem box27768_2_gram20_left_eq : splitChild? row27768Orientation.signs box27768_2_gram0_right 0 0 1 2 (82651442371114) false = box27768_2_gram20_left := by decide +kernel

private def box27768_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram0_right 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box27768_2_gram20_right : Option (Grid 12) := box27768_2_gram20_rightRows.map Grid.ofRows
private theorem box27768_2_gram20_right_eq : splitChild? row27768Orientation.signs box27768_2_gram0_right 0 0 1 2 (82651442371114) true = box27768_2_gram20_right := by decide +kernel

private def box27768_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram20_left.bind (run row27768Orientation.signs 4 0x82a752a1a2713210))).map Grid.toRows)
private def box27768_2_gram21_run0 : Option (Grid 12) := box27768_2_gram21_run0Rows.map Grid.ofRows
private theorem box27768_2_gram21_run0_eq : (box27768_2_gram20_left.bind (run row27768Orientation.signs 4 0x82a752a1a2713210)) = box27768_2_gram21_run0 := by decide +kernel

private theorem box27768_2_gram21_run : box27768_2_gram20_left.bind (run row27768Orientation.signs 4 0x82a752a1a2713210) = box27768_2_gram21_run0 :=
  box27768_2_gram21_run0_eq

private def box27768_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram21_run0 0 0 0 5 (158793572483719) false).map Grid.toRows)
private def box27768_2_gram21_left : Option (Grid 12) := box27768_2_gram21_leftRows.map Grid.ofRows
private theorem box27768_2_gram21_left_eq : splitChild? row27768Orientation.signs box27768_2_gram21_run0 0 0 0 5 (158793572483719) false = box27768_2_gram21_left := by decide +kernel

private def box27768_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram21_run0 0 0 0 5 (158793572483719) true).map Grid.toRows)
private def box27768_2_gram21_right : Option (Grid 12) := box27768_2_gram21_rightRows.map Grid.ofRows
private theorem box27768_2_gram21_right_eq : splitChild? row27768Orientation.signs box27768_2_gram21_run0 0 0 0 5 (158793572483719) true = box27768_2_gram21_right := by decide +kernel

private def box27768_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram21_left.bind (run row27768Orientation.signs 2 0x92534051))).map Grid.toRows)
private def box27768_2_gram22_run0 : Option (Grid 12) := box27768_2_gram22_run0Rows.map Grid.ofRows
private theorem box27768_2_gram22_run0_eq : (box27768_2_gram21_left.bind (run row27768Orientation.signs 2 0x92534051)) = box27768_2_gram22_run0 := by decide +kernel

private theorem box27768_2_gram22_run : box27768_2_gram21_left.bind (run row27768Orientation.signs 2 0x92534051) = box27768_2_gram22_run0 :=
  box27768_2_gram22_run0_eq

private def box27768_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram22_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box27768_2_gram22_left : Option (Grid 12) := box27768_2_gram22_leftRows.map Grid.ofRows
private theorem box27768_2_gram22_left_eq : splitChild? row27768Orientation.signs box27768_2_gram22_run0 0 0 1 2 (49202486147500) false = box27768_2_gram22_left := by decide +kernel

private def box27768_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram22_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box27768_2_gram22_right : Option (Grid 12) := box27768_2_gram22_rightRows.map Grid.ofRows
private theorem box27768_2_gram22_right_eq : splitChild? row27768Orientation.signs box27768_2_gram22_run0 0 0 1 2 (49202486147500) true = box27768_2_gram22_right := by decide +kernel

private def box27768_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram22_left.bind (run row27768Orientation.signs 17 0xa490a9536072a0817081a321a0218021a983a0837642983282a1a271a32192503210))).map Grid.toRows)
private def box27768_2_gram23_run0 : Option (Grid 12) := box27768_2_gram23_run0Rows.map Grid.ofRows
private theorem box27768_2_gram23_run0_eq : (box27768_2_gram22_left.bind (run row27768Orientation.signs 17 0xa490a9536072a0817081a321a0218021a983a0837642983282a1a271a32192503210)) = box27768_2_gram23_run0 := by decide +kernel

private theorem box27768_2_gram23_run : box27768_2_gram22_left.bind (run row27768Orientation.signs 17 0xa490a9536072a0817081a321a0218021a983a0837642983282a1a271a32192503210) = box27768_2_gram23_run0 :=
  box27768_2_gram23_run0_eq

private def box27768_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram23_run0 0 0 0 5 (135742263295922) false).map Grid.toRows)
private def box27768_2_gram23_left : Option (Grid 12) := box27768_2_gram23_leftRows.map Grid.ofRows
private theorem box27768_2_gram23_left_eq : splitChild? row27768Orientation.signs box27768_2_gram23_run0 0 0 0 5 (135742263295922) false = box27768_2_gram23_left := by decide +kernel

private def box27768_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram23_run0 0 0 0 5 (135742263295922) true).map Grid.toRows)
private def box27768_2_gram23_right : Option (Grid 12) := box27768_2_gram23_rightRows.map Grid.ofRows
private theorem box27768_2_gram23_right_eq : splitChild? row27768Orientation.signs box27768_2_gram23_run0 0 0 0 5 (135742263295922) true = box27768_2_gram23_right := by decide +kernel

private def box27768_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram23_left.bind (run row27768Orientation.signs 32 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b684a5a0548593905398328490a480925086409540905360218490954084a5b264a054859390539832843243909250954042109053405132509150615053105210))).map Grid.toRows)
private def box27768_2_gram24_run0 : Option (Grid 12) := box27768_2_gram24_run0Rows.map Grid.ofRows
private theorem box27768_2_gram24_run0_eq : (box27768_2_gram23_left.bind (run row27768Orientation.signs 32 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b684a5a0548593905398328490a480925086409540905360218490954084a5b264a054859390539832843243909250954042109053405132509150615053105210)) = box27768_2_gram24_run0 := by decide +kernel

private def box27768_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram24_run0.bind (run row27768Orientation.signs 30 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b6))).map Grid.toRows)
private def box27768_2_gram24_run32 : Option (Grid 12) := box27768_2_gram24_run32Rows.map Grid.ofRows
private theorem box27768_2_gram24_run32_eq : (box27768_2_gram24_run0.bind (run row27768Orientation.signs 30 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b6)) = box27768_2_gram24_run32 := by decide +kernel

private theorem box27768_2_gram24_run : box27768_2_gram23_left.bind (run row27768Orientation.signs 62 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b684a5a0548593905398328490a480925086409540905360218490954084a5b264a054859390539832843243909250954042109053405132509150615053105210) = box27768_2_gram24_run32 :=
  run_from_eq row27768Orientation.signs 32 30 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b684a5a0548593905398328490a480925086409540905360218490954084a5b264a054859390539832843243909250954042109053405132509150615053105210 box27768_2_gram24_run0_eq (box27768_2_gram24_run32_eq)

private def box27768_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram24_run32 0 0 1 2 (32478008035693) false).map Grid.toRows)
private def box27768_2_gram24_left : Option (Grid 12) := box27768_2_gram24_leftRows.map Grid.ofRows
private theorem box27768_2_gram24_left_eq : splitChild? row27768Orientation.signs box27768_2_gram24_run32 0 0 1 2 (32478008035693) false = box27768_2_gram24_left := by decide +kernel

private def box27768_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram24_run32 0 0 1 2 (32478008035693) true).map Grid.toRows)
private def box27768_2_gram24_right : Option (Grid 12) := box27768_2_gram24_rightRows.map Grid.ofRows
private theorem box27768_2_gram24_right_eq : splitChild? row27768Orientation.signs box27768_2_gram24_run32 0 0 1 2 (32478008035693) true = box27768_2_gram24_right := by decide +kernel

private def box27768_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram24_left.bind (run row27768Orientation.signs 14 0x82b686a5b285b264859385a2983282a1a2714251a621612082105210))).map Grid.toRows)
private def box27768_2_gram25_run0 : Option (Grid 12) := box27768_2_gram25_run0Rows.map Grid.ofRows
private theorem box27768_2_gram25_run0_eq : (box27768_2_gram24_left.bind (run row27768Orientation.signs 14 0x82b686a5b285b264859385a2983282a1a2714251a621612082105210)) = box27768_2_gram25_run0 := by decide +kernel

private theorem box27768_2_gram25_run : box27768_2_gram24_left.bind (run row27768Orientation.signs 14 0x82b686a5b285b264859385a2983282a1a2714251a621612082105210) = box27768_2_gram25_run0 :=
  box27768_2_gram25_run0_eq

def box27768_2_gram25 : Tree 12 := .close 14 0x82b686a5b285b264859385a2983282a1a2714251a621612082105210
private theorem box27768_2_gram25_checked : box27768_2_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram25_run (by decide +kernel)

private def box27768_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram24_right.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859385a2a62196506150984086b996b898b682b6847686a584a56182a621762180216021a4809650615096b882b684a5b264859361826072983282a1a271425192318621a021802170216021615052103210))).map Grid.toRows)
private def box27768_2_gram26_run0 : Option (Grid 12) := box27768_2_gram26_run0Rows.map Grid.ofRows
private theorem box27768_2_gram26_run0_eq : (box27768_2_gram24_right.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859385a2a62196506150984086b996b898b682b6847686a584a56182a621762180216021a4809650615096b882b684a5b264859361826072983282a1a271425192318621a021802170216021615052103210)) = box27768_2_gram26_run0 := by decide +kernel

private def box27768_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram26_run0.bind (run row27768Orientation.signs 13 0x86b996b898b686a5859385a2a62196506150984086b996b898b6))).map Grid.toRows)
private def box27768_2_gram26_run32 : Option (Grid 12) := box27768_2_gram26_run32Rows.map Grid.ofRows
private theorem box27768_2_gram26_run32_eq : (box27768_2_gram26_run0.bind (run row27768Orientation.signs 13 0x86b996b898b686a5859385a2a62196506150984086b996b898b6)) = box27768_2_gram26_run32 := by decide +kernel

private theorem box27768_2_gram26_run : box27768_2_gram24_right.bind (run row27768Orientation.signs 45 0x86b996b898b686a5859385a2a62196506150984086b996b898b682b6847686a584a56182a621762180216021a4809650615096b882b684a5b264859361826072983282a1a271425192318621a021802170216021615052103210) = box27768_2_gram26_run32 :=
  run_from_eq row27768Orientation.signs 32 13 0x86b996b898b686a5859385a2a62196506150984086b996b898b682b6847686a584a56182a621762180216021a4809650615096b882b684a5b264859361826072983282a1a271425192318621a021802170216021615052103210 box27768_2_gram26_run0_eq (box27768_2_gram26_run32_eq)

def box27768_2_gram26 : Tree 12 := .close 45 0x86b996b898b686a5859385a2a62196506150984086b996b898b682b6847686a584a56182a621762180216021a4809650615096b882b684a5b264859361826072983282a1a271425192318621a021802170216021615052103210
private theorem box27768_2_gram26_checked : box27768_2_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram26_run (by decide +kernel)

def box27768_2_gram24 : Tree 12 := .split 62 0x82b6618260216150864082b684a561826021a4806150864082b684a5a05461826021a4806150864082b684a59154a05490536182a4808640954082b684a5a0548593905398328490a480925086409540905360218490954084a5b264a054859390539832843243909250954042109053405132509150615053105210 1 2 (32478008035693) box27768_2_gram25 box27768_2_gram26
private theorem box27768_2_gram24_checked : box27768_2_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram24_run box27768_2_gram24_left_eq box27768_2_gram24_right_eq box27768_2_gram25_checked box27768_2_gram26_checked

private def box27768_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram23_right.bind (run row27768Orientation.signs 32 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a09570846084904380436072a081708153414231762184a084904390a980615098408640a09560849543904380435341843184a04390a980431084a5a05485934051a45043505310))).map Grid.toRows)
private def box27768_2_gram27_run0 : Option (Grid 12) := box27768_2_gram27_run0Rows.map Grid.ofRows
private theorem box27768_2_gram27_run0_eq : (box27768_2_gram23_right.bind (run row27768Orientation.signs 32 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a09570846084904380436072a081708153414231762184a084904390a980615098408640a09560849543904380435341843184a04390a980431084a5a05485934051a45043505310)) = box27768_2_gram27_run0 := by decide +kernel

private def box27768_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram27_run0.bind (run row27768Orientation.signs 27 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a095708460849043))).map Grid.toRows)
private def box27768_2_gram27_run32 : Option (Grid 12) := box27768_2_gram27_run32Rows.map Grid.ofRows
private theorem box27768_2_gram27_run32_eq : (box27768_2_gram27_run0.bind (run row27768Orientation.signs 27 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a095708460849043)) = box27768_2_gram27_run32 := by decide +kernel

private theorem box27768_2_gram27_run : box27768_2_gram23_right.bind (run row27768Orientation.signs 59 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a09570846084904380436072a081708153414231762184a084904390a980615098408640a09560849543904380435341843184a04390a980431084a5a05485934051a45043505310) = box27768_2_gram27_run32 :=
  run_from_eq row27768Orientation.signs 32 27 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a09570846084904380436072a081708153414231762184a084904390a980615098408640a09560849543904380435341843184a04390a980431084a5a05485934051a45043505310 box27768_2_gram27_run0_eq (box27768_2_gram27_run32_eq)

def box27768_2_gram27 : Tree 12 := .close 59 0x8261615086b996b8618798b682b686a56084b2648593984380436072a621762184a0849096506150984096b86187a09570846084904380436072a081708153414231762184a084904390a980615098408640a09560849543904380435341843184a04390a980431084a5a05485934051a45043505310
private theorem box27768_2_gram27_checked : box27768_2_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram27_run (by decide +kernel)

def box27768_2_gram23 : Tree 12 := .split 17 0xa490a9536072a0817081a321a0218021a983a0837642983282a1a271a32192503210 0 5 (135742263295922) box27768_2_gram24 box27768_2_gram27
private theorem box27768_2_gram23_checked : box27768_2_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram23_run box27768_2_gram23_left_eq box27768_2_gram23_right_eq box27768_2_gram24_checked box27768_2_gram27_checked

private def box27768_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram22_right.bind (run row27768Orientation.signs 9 0xa021a032803273a152a18271a32163203210))).map Grid.toRows)
private def box27768_2_gram28_run0 : Option (Grid 12) := box27768_2_gram28_run0Rows.map Grid.ofRows
private theorem box27768_2_gram28_run0_eq : (box27768_2_gram22_right.bind (run row27768Orientation.signs 9 0xa021a032803273a152a18271a32163203210)) = box27768_2_gram28_run0 := by decide +kernel

private theorem box27768_2_gram28_run : box27768_2_gram22_right.bind (run row27768Orientation.signs 9 0xa021a032803273a152a18271a32163203210) = box27768_2_gram28_run0 :=
  box27768_2_gram28_run0_eq

private def box27768_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram28_run0 0 0 0 5 (135742263295922) false).map Grid.toRows)
private def box27768_2_gram28_left : Option (Grid 12) := box27768_2_gram28_leftRows.map Grid.ofRows
private theorem box27768_2_gram28_left_eq : splitChild? row27768Orientation.signs box27768_2_gram28_run0 0 0 0 5 (135742263295922) false = box27768_2_gram28_left := by decide +kernel

private def box27768_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram28_run0 0 0 0 5 (135742263295922) true).map Grid.toRows)
private def box27768_2_gram28_right : Option (Grid 12) := box27768_2_gram28_rightRows.map Grid.ofRows
private theorem box27768_2_gram28_right_eq : splitChild? row27768Orientation.signs box27768_2_gram28_run0 0 0 0 5 (135742263295922) true = box27768_2_gram28_right := by decide +kernel

private def box27768_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram28_left.bind (run row27768Orientation.signs 5 0x90537642435091505310))).map Grid.toRows)
private def box27768_2_gram29_run0 : Option (Grid 12) := box27768_2_gram29_run0Rows.map Grid.ofRows
private theorem box27768_2_gram29_run0_eq : (box27768_2_gram28_left.bind (run row27768Orientation.signs 5 0x90537642435091505310)) = box27768_2_gram29_run0 := by decide +kernel

private theorem box27768_2_gram29_run : box27768_2_gram28_left.bind (run row27768Orientation.signs 5 0x90537642435091505310) = box27768_2_gram29_run0 :=
  box27768_2_gram29_run0_eq

private def box27768_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram29_run0 0 0 1 2 (65926964259307) false).map Grid.toRows)
private def box27768_2_gram29_left : Option (Grid 12) := box27768_2_gram29_leftRows.map Grid.ofRows
private theorem box27768_2_gram29_left_eq : splitChild? row27768Orientation.signs box27768_2_gram29_run0 0 0 1 2 (65926964259307) false = box27768_2_gram29_left := by decide +kernel

private def box27768_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram29_run0 0 0 1 2 (65926964259307) true).map Grid.toRows)
private def box27768_2_gram29_right : Option (Grid 12) := box27768_2_gram29_rightRows.map Grid.ofRows
private theorem box27768_2_gram29_right_eq : splitChild? row27768Orientation.signs box27768_2_gram29_run0 0 0 1 2 (65926964259307) true = box27768_2_gram29_right := by decide +kernel

private def box27768_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram29_left.bind (run row27768Orientation.signs 16 0x86b996b898b686a5a621965096408593615260529832a2718271923152103210))).map Grid.toRows)
private def box27768_2_gram30_run0 : Option (Grid 12) := box27768_2_gram30_run0Rows.map Grid.ofRows
private theorem box27768_2_gram30_run0_eq : (box27768_2_gram29_left.bind (run row27768Orientation.signs 16 0x86b996b898b686a5a621965096408593615260529832a2718271923152103210)) = box27768_2_gram30_run0 := by decide +kernel

private theorem box27768_2_gram30_run : box27768_2_gram29_left.bind (run row27768Orientation.signs 16 0x86b996b898b686a5a621965096408593615260529832a2718271923152103210) = box27768_2_gram30_run0 :=
  box27768_2_gram30_run0_eq

def box27768_2_gram30 : Tree 12 := .close 16 0x86b996b898b686a5a621965096408593615260529832a2718271923152103210
private theorem box27768_2_gram30_checked : box27768_2_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram30_run (by decide +kernel)

private def box27768_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram29_right.bind (run row27768Orientation.signs 17 0x63b996b8b39898b69832867176219640b3a863526152605263424251923152103210))).map Grid.toRows)
private def box27768_2_gram31_run0 : Option (Grid 12) := box27768_2_gram31_run0Rows.map Grid.ofRows
private theorem box27768_2_gram31_run0_eq : (box27768_2_gram29_right.bind (run row27768Orientation.signs 17 0x63b996b8b39898b69832867176219640b3a863526152605263424251923152103210)) = box27768_2_gram31_run0 := by decide +kernel

private theorem box27768_2_gram31_run : box27768_2_gram29_right.bind (run row27768Orientation.signs 17 0x63b996b8b39898b69832867176219640b3a863526152605263424251923152103210) = box27768_2_gram31_run0 :=
  box27768_2_gram31_run0_eq

def box27768_2_gram31 : Tree 12 := .close 17 0x63b996b8b39898b69832867176219640b3a863526152605263424251923152103210
private theorem box27768_2_gram31_checked : box27768_2_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram31_run (by decide +kernel)

def box27768_2_gram29 : Tree 12 := .split 5 0x90537642435091505310 1 2 (65926964259307) box27768_2_gram30 box27768_2_gram31
private theorem box27768_2_gram29_checked : box27768_2_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram29_run box27768_2_gram29_left_eq box27768_2_gram29_right_eq box27768_2_gram30_checked box27768_2_gram31_checked

private def box27768_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram28_right.bind (run row27768Orientation.signs 32 0x8162615252a1a2818261615086b996b8618798b682b66084b2648043867184314231762184a043909640431084a5a475a05485939053a4526152605276429832753260514051923143509150954053105210))).map Grid.toRows)
private def box27768_2_gram32_run0 : Option (Grid 12) := box27768_2_gram32_run0Rows.map Grid.ofRows
private theorem box27768_2_gram32_run0_eq : (box27768_2_gram28_right.bind (run row27768Orientation.signs 32 0x8162615252a1a2818261615086b996b8618798b682b66084b2648043867184314231762184a043909640431084a5a475a05485939053a4526152605276429832753260514051923143509150954053105210)) = box27768_2_gram32_run0 := by decide +kernel

private def box27768_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram32_run0.bind (run row27768Orientation.signs 9 0x8162615252a1a2818261615086b996b86187))).map Grid.toRows)
private def box27768_2_gram32_run32 : Option (Grid 12) := box27768_2_gram32_run32Rows.map Grid.ofRows
private theorem box27768_2_gram32_run32_eq : (box27768_2_gram32_run0.bind (run row27768Orientation.signs 9 0x8162615252a1a2818261615086b996b86187)) = box27768_2_gram32_run32 := by decide +kernel

private theorem box27768_2_gram32_run : box27768_2_gram28_right.bind (run row27768Orientation.signs 41 0x8162615252a1a2818261615086b996b8618798b682b66084b2648043867184314231762184a043909640431084a5a475a05485939053a4526152605276429832753260514051923143509150954053105210) = box27768_2_gram32_run32 :=
  run_from_eq row27768Orientation.signs 32 9 0x8162615252a1a2818261615086b996b8618798b682b66084b2648043867184314231762184a043909640431084a5a475a05485939053a4526152605276429832753260514051923143509150954053105210 box27768_2_gram32_run0_eq (box27768_2_gram32_run32_eq)

def box27768_2_gram32 : Tree 12 := .close 41 0x8162615252a1a2818261615086b996b8618798b682b66084b2648043867184314231762184a043909640431084a5a475a05485939053a4526152605276429832753260514051923143509150954053105210
private theorem box27768_2_gram32_checked : box27768_2_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram32_run (by decide +kernel)

def box27768_2_gram28 : Tree 12 := .split 9 0xa021a032803273a152a18271a32163203210 0 5 (135742263295922) box27768_2_gram29 box27768_2_gram32
private theorem box27768_2_gram28_checked : box27768_2_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram28_run box27768_2_gram28_left_eq box27768_2_gram28_right_eq box27768_2_gram29_checked box27768_2_gram32_checked

def box27768_2_gram22 : Tree 12 := .split 2 0x92534051 1 2 (49202486147500) box27768_2_gram23 box27768_2_gram28
private theorem box27768_2_gram22_checked : box27768_2_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram22_run box27768_2_gram22_left_eq box27768_2_gram22_right_eq box27768_2_gram23_checked box27768_2_gram28_checked

private def box27768_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram21_right.bind (run row27768Orientation.signs 2 0x4390a051))).map Grid.toRows)
private def box27768_2_gram33_run0 : Option (Grid 12) := box27768_2_gram33_run0Rows.map Grid.ofRows
private theorem box27768_2_gram33_run0_eq : (box27768_2_gram21_right.bind (run row27768Orientation.signs 2 0x4390a051)) = box27768_2_gram33_run0 := by decide +kernel

private theorem box27768_2_gram33_run : box27768_2_gram21_right.bind (run row27768Orientation.signs 2 0x4390a051) = box27768_2_gram33_run0 :=
  box27768_2_gram33_run0_eq

private def box27768_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram33_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box27768_2_gram33_left : Option (Grid 12) := box27768_2_gram33_leftRows.map Grid.ofRows
private theorem box27768_2_gram33_left_eq : splitChild? row27768Orientation.signs box27768_2_gram33_run0 0 0 1 2 (49202486147500) false = box27768_2_gram33_left := by decide +kernel

private def box27768_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram33_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box27768_2_gram33_right : Option (Grid 12) := box27768_2_gram33_rightRows.map Grid.ofRows
private theorem box27768_2_gram33_right_eq : splitChild? row27768Orientation.signs box27768_2_gram33_run0 0 0 1 2 (49202486147500) true = box27768_2_gram33_right := by decide +kernel

private def box27768_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram33_left.bind (run row27768Orientation.signs 32 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a18061508640a0956084607280a150a1a0817081a05184a08490a980a180a45098308493a9837642983280a1a0818021a083925382a152a13281a2718271a3213210))).map Grid.toRows)
private def box27768_2_gram34_run0 : Option (Grid 12) := box27768_2_gram34_run0Rows.map Grid.ofRows
private theorem box27768_2_gram34_run0_eq : (box27768_2_gram33_left.bind (run row27768Orientation.signs 32 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a18061508640a0956084607280a150a1a0817081a05184a08490a980a180a45098308493a9837642983280a1a0818021a083925382a152a13281a2718271a3213210)) = box27768_2_gram34_run0 := by decide +kernel

private def box27768_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram34_run0.bind (run row27768Orientation.signs 27 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a180))).map Grid.toRows)
private def box27768_2_gram34_run32 : Option (Grid 12) := box27768_2_gram34_run32Rows.map Grid.ofRows
private theorem box27768_2_gram34_run32_eq : (box27768_2_gram34_run0.bind (run row27768Orientation.signs 27 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a180)) = box27768_2_gram34_run32 := by decide +kernel

private theorem box27768_2_gram34_run : box27768_2_gram33_left.bind (run row27768Orientation.signs 59 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a18061508640a0956084607280a150a1a0817081a05184a08490a980a180a45098308493a9837642983280a1a0818021a083925382a152a13281a2718271a3213210) = box27768_2_gram34_run32 :=
  run_from_eq row27768Orientation.signs 32 27 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a18061508640a0956084607280a150a1a0817081a05184a08490a980a180a45098308493a9837642983280a1a0818021a083925382a152a13281a2718271a3213210 box27768_2_gram34_run0_eq (box27768_2_gram34_run32_eq)

def box27768_2_gram34 : Tree 12 := .close 59 0x86b996b898b6867487a1762184a0a180615096409830841096b861876084607287a180a150a1a0817081a0514051762184a081a0a18061508640a0956084607280a150a1a0817081a05184a08490a980a180a45098308493a9837642983280a1a0818021a083925382a152a13281a2718271a3213210
private theorem box27768_2_gram34_checked : box27768_2_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram34_run (by decide +kernel)

private def box27768_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram33_right.bind (run row27768Orientation.signs 7 0x3041432143904350425140515210))).map Grid.toRows)
private def box27768_2_gram35_run0 : Option (Grid 12) := box27768_2_gram35_run0Rows.map Grid.ofRows
private theorem box27768_2_gram35_run0_eq : (box27768_2_gram33_right.bind (run row27768Orientation.signs 7 0x3041432143904350425140515210)) = box27768_2_gram35_run0 := by decide +kernel

private theorem box27768_2_gram35_run : box27768_2_gram33_right.bind (run row27768Orientation.signs 7 0x3041432143904350425140515210) = box27768_2_gram35_run0 :=
  box27768_2_gram35_run0_eq

def box27768_2_gram35 : Tree 12 := .close 7 0x3041432143904350425140515210
private theorem box27768_2_gram35_checked : box27768_2_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram35_run (by decide +kernel)

def box27768_2_gram33 : Tree 12 := .split 2 0x4390a051 1 2 (49202486147500) box27768_2_gram34 box27768_2_gram35
private theorem box27768_2_gram33_checked : box27768_2_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram33_run box27768_2_gram33_left_eq box27768_2_gram33_right_eq box27768_2_gram34_checked box27768_2_gram35_checked

def box27768_2_gram21 : Tree 12 := .split 4 0x82a752a1a2713210 0 5 (158793572483719) box27768_2_gram22 box27768_2_gram33
private theorem box27768_2_gram21_checked : box27768_2_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram21_run box27768_2_gram21_left_eq box27768_2_gram21_right_eq box27768_2_gram22_checked box27768_2_gram33_checked

private def box27768_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram20_right.bind (run row27768Orientation.signs 25 0x51626152613252a121305210321063a88671a6217621a32121306320321061527642604252a1a25142515021213052103210))).map Grid.toRows)
private def box27768_2_gram36_run0 : Option (Grid 12) := box27768_2_gram36_run0Rows.map Grid.ofRows
private theorem box27768_2_gram36_run0_eq : (box27768_2_gram20_right.bind (run row27768Orientation.signs 25 0x51626152613252a121305210321063a88671a6217621a32121306320321061527642604252a1a25142515021213052103210)) = box27768_2_gram36_run0 := by decide +kernel

private theorem box27768_2_gram36_run : box27768_2_gram20_right.bind (run row27768Orientation.signs 25 0x51626152613252a121305210321063a88671a6217621a32121306320321061527642604252a1a25142515021213052103210) = box27768_2_gram36_run0 :=
  box27768_2_gram36_run0_eq

def box27768_2_gram36 : Tree 12 := .close 25 0x51626152613252a121305210321063a88671a6217621a32121306320321061527642604252a1a25142515021213052103210
private theorem box27768_2_gram36_checked : box27768_2_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram36_run (by decide +kernel)

def box27768_2_gram20 : Tree 12 := .split 0 0x0 1 2 (82651442371114) box27768_2_gram21 box27768_2_gram36
theorem box27768_2_gram20_checked : box27768_2_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram20_run box27768_2_gram20_left_eq box27768_2_gram20_right_eq box27768_2_gram21_checked box27768_2_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
