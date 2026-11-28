module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03.Bounds

/-! # Gram checks for row 27768 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_3_gram22_run : box27768_3_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_3_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_3_gram0_right

private def box27768_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram0_right 0 0 1 2 (83458715433106) false).map Grid.toRows)
private def box27768_3_gram22_left : Option (Grid 12) := box27768_3_gram22_leftRows.map Grid.ofRows
private theorem box27768_3_gram22_left_eq : splitChild? row27768Orientation.signs box27768_3_gram0_right 0 0 1 2 (83458715433106) false = box27768_3_gram22_left := by decide +kernel

private def box27768_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram0_right 0 0 1 2 (83458715433106) true).map Grid.toRows)
private def box27768_3_gram22_right : Option (Grid 12) := box27768_3_gram22_rightRows.map Grid.ofRows
private theorem box27768_3_gram22_right_eq : splitChild? row27768Orientation.signs box27768_3_gram0_right 0 0 1 2 (83458715433106) true = box27768_3_gram22_right := by decide +kernel

private def box27768_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram22_left.bind (run row27768Orientation.signs 2 0x82a7a271))).map Grid.toRows)
private def box27768_3_gram23_run0 : Option (Grid 12) := box27768_3_gram23_run0Rows.map Grid.ofRows
private theorem box27768_3_gram23_run0_eq : (box27768_3_gram22_left.bind (run row27768Orientation.signs 2 0x82a7a271)) = box27768_3_gram23_run0 := by decide +kernel

private theorem box27768_3_gram23_run : box27768_3_gram22_left.bind (run row27768Orientation.signs 2 0x82a7a271) = box27768_3_gram23_run0 :=
  box27768_3_gram23_run0_eq

private def box27768_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram23_run0 0 0 0 5 (159321850168625) false).map Grid.toRows)
private def box27768_3_gram23_left : Option (Grid 12) := box27768_3_gram23_leftRows.map Grid.ofRows
private theorem box27768_3_gram23_left_eq : splitChild? row27768Orientation.signs box27768_3_gram23_run0 0 0 0 5 (159321850168625) false = box27768_3_gram23_left := by decide +kernel

private def box27768_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram23_run0 0 0 0 5 (159321850168625) true).map Grid.toRows)
private def box27768_3_gram23_right : Option (Grid 12) := box27768_3_gram23_rightRows.map Grid.ofRows
private theorem box27768_3_gram23_right_eq : splitChild? row27768Orientation.signs box27768_3_gram23_run0 0 0 0 5 (159321850168625) true = box27768_3_gram23_right := by decide +kernel

private def box27768_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram23_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_3_gram24_run0 : Option (Grid 12) := box27768_3_gram24_run0Rows.map Grid.ofRows
private theorem box27768_3_gram24_run0_eq : (box27768_3_gram23_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_3_gram24_run0 := by decide +kernel

private theorem box27768_3_gram24_run : box27768_3_gram23_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_3_gram24_run0 :=
  box27768_3_gram24_run0_eq

private def box27768_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram24_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box27768_3_gram24_left : Option (Grid 12) := box27768_3_gram24_leftRows.map Grid.ofRows
private theorem box27768_3_gram24_left_eq : splitChild? row27768Orientation.signs box27768_3_gram24_run0 0 0 1 2 (50143490294874) false = box27768_3_gram24_left := by decide +kernel

private def box27768_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram24_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box27768_3_gram24_right : Option (Grid 12) := box27768_3_gram24_rightRows.map Grid.ofRows
private theorem box27768_3_gram24_right_eq : splitChild? row27768Orientation.signs box27768_3_gram24_run0 0 0 1 2 (50143490294874) true = box27768_3_gram24_right := by decide +kernel

private def box27768_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram24_left.bind (run row27768Orientation.signs 12 0xa081a0218021a983a083983282a1a271a321925052103210))).map Grid.toRows)
private def box27768_3_gram25_run0 : Option (Grid 12) := box27768_3_gram25_run0Rows.map Grid.ofRows
private theorem box27768_3_gram25_run0_eq : (box27768_3_gram24_left.bind (run row27768Orientation.signs 12 0xa081a0218021a983a083983282a1a271a321925052103210)) = box27768_3_gram25_run0 := by decide +kernel

private theorem box27768_3_gram25_run : box27768_3_gram24_left.bind (run row27768Orientation.signs 12 0xa081a0218021a983a083983282a1a271a321925052103210) = box27768_3_gram25_run0 :=
  box27768_3_gram25_run0_eq

private def box27768_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram25_run0 0 0 0 5 (136349961869815) false).map Grid.toRows)
private def box27768_3_gram25_left : Option (Grid 12) := box27768_3_gram25_leftRows.map Grid.ofRows
private theorem box27768_3_gram25_left_eq : splitChild? row27768Orientation.signs box27768_3_gram25_run0 0 0 0 5 (136349961869815) false = box27768_3_gram25_left := by decide +kernel

private def box27768_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram25_run0 0 0 0 5 (136349961869815) true).map Grid.toRows)
private def box27768_3_gram25_right : Option (Grid 12) := box27768_3_gram25_rightRows.map Grid.ofRows
private theorem box27768_3_gram25_right_eq : splitChild? row27768Orientation.signs box27768_3_gram25_run0 0 0 0 5 (136349961869815) true = box27768_3_gram25_right := by decide +kernel

private def box27768_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram25_left.bind (run row27768Orientation.signs 32 0xa480954084a59154a054b59390538490a4806150954084a5a0548593905398326021849092506150954084a58593905376429832a4509250915095409053425140516021954053105210))).map Grid.toRows)
private def box27768_3_gram26_run0 : Option (Grid 12) := box27768_3_gram26_run0Rows.map Grid.ofRows
private theorem box27768_3_gram26_run0_eq : (box27768_3_gram25_left.bind (run row27768Orientation.signs 32 0xa480954084a59154a054b59390538490a4806150954084a5a0548593905398326021849092506150954084a58593905376429832a4509250915095409053425140516021954053105210)) = box27768_3_gram26_run0 := by decide +kernel

private def box27768_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram26_run0.bind (run row27768Orientation.signs 5 0xa480954084a59154a054))).map Grid.toRows)
private def box27768_3_gram26_run32 : Option (Grid 12) := box27768_3_gram26_run32Rows.map Grid.ofRows
private theorem box27768_3_gram26_run32_eq : (box27768_3_gram26_run0.bind (run row27768Orientation.signs 5 0xa480954084a59154a054)) = box27768_3_gram26_run32 := by decide +kernel

private theorem box27768_3_gram26_run : box27768_3_gram25_left.bind (run row27768Orientation.signs 37 0xa480954084a59154a054b59390538490a4806150954084a5a0548593905398326021849092506150954084a58593905376429832a4509250915095409053425140516021954053105210) = box27768_3_gram26_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0xa480954084a59154a054b59390538490a4806150954084a5a0548593905398326021849092506150954084a58593905376429832a4509250915095409053425140516021954053105210 box27768_3_gram26_run0_eq (box27768_3_gram26_run32_eq)

private def box27768_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram26_run32 0 0 1 2 (33485877725758) false).map Grid.toRows)
private def box27768_3_gram26_left : Option (Grid 12) := box27768_3_gram26_leftRows.map Grid.ofRows
private theorem box27768_3_gram26_left_eq : splitChild? row27768Orientation.signs box27768_3_gram26_run32 0 0 1 2 (33485877725758) false = box27768_3_gram26_left := by decide +kernel

private def box27768_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram26_run32 0 0 1 2 (33485877725758) true).map Grid.toRows)
private def box27768_3_gram26_right : Option (Grid 12) := box27768_3_gram26_rightRows.map Grid.ofRows
private theorem box27768_3_gram26_right_eq : splitChild? row27768Orientation.signs box27768_3_gram26_run32 0 0 1 2 (33485877725758) true = box27768_3_gram26_right := by decide +kernel

private def box27768_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram26_left.bind (run row27768Orientation.signs 11 0x21a882b6b285b26485a2a27142518621612082105210))).map Grid.toRows)
private def box27768_3_gram27_run0 : Option (Grid 12) := box27768_3_gram27_run0Rows.map Grid.ofRows
private theorem box27768_3_gram27_run0_eq : (box27768_3_gram26_left.bind (run row27768Orientation.signs 11 0x21a882b6b285b26485a2a27142518621612082105210)) = box27768_3_gram27_run0 := by decide +kernel

private theorem box27768_3_gram27_run : box27768_3_gram26_left.bind (run row27768Orientation.signs 11 0x21a882b6b285b26485a2a27142518621612082105210) = box27768_3_gram27_run0 :=
  box27768_3_gram27_run0_eq

def box27768_3_gram27 : Tree 12 := .close 11 0x21a882b6b285b26485a2a27142518621612082105210
private theorem box27768_3_gram27_checked : box27768_3_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram27_run (by decide +kernel)

private def box27768_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram26_right.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6618286216021615082b6618286216021615082b661826072702160216150864082b684a5b264859386726072983282a17081a271425192317621802160213210))).map Grid.toRows)
private def box27768_3_gram28_run0 : Option (Grid 12) := box27768_3_gram28_run0Rows.map Grid.ofRows
private theorem box27768_3_gram28_run0_eq : (box27768_3_gram26_right.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6618286216021615082b6618286216021615082b661826072702160216150864082b684a5b264859386726072983282a17081a271425192317621802160213210)) = box27768_3_gram28_run0 := by decide +kernel

private def box27768_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram28_run0.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6))).map Grid.toRows)
private def box27768_3_gram28_run32 : Option (Grid 12) := box27768_3_gram28_run32Rows.map Grid.ofRows
private theorem box27768_3_gram28_run32_eq : (box27768_3_gram28_run0.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6)) = box27768_3_gram28_run32 := by decide +kernel

private def box27768_3_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram28_run32.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182))).map Grid.toRows)
private def box27768_3_gram28_run64 : Option (Grid 12) := box27768_3_gram28_run64Rows.map Grid.ofRows
private theorem box27768_3_gram28_run64_eq : (box27768_3_gram28_run32.bind (run row27768Orientation.signs 32 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182)) = box27768_3_gram28_run64 := by decide +kernel

private def box27768_3_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram28_run64.bind (run row27768Orientation.signs 10 0x86b996b898b686a5859381936182983282a1a621))).map Grid.toRows)
private def box27768_3_gram28_run96 : Option (Grid 12) := box27768_3_gram28_run96Rows.map Grid.ofRows
private theorem box27768_3_gram28_run96_eq : (box27768_3_gram28_run64.bind (run row27768Orientation.signs 10 0x86b996b898b686a5859381936182983282a1a621)) = box27768_3_gram28_run96 := by decide +kernel

private theorem box27768_3_gram28_run : box27768_3_gram26_right.bind (run row27768Orientation.signs 106 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6618286216021615082b6618286216021615082b661826072702160216150864082b684a5b264859386726072983282a17081a271425192317621802160213210) = box27768_3_gram28_run96 :=
  run_from_eq row27768Orientation.signs 32 74 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6618286216021615082b6618286216021615082b661826072702160216150864082b684a5b264859386726072983282a17081a271425192317621802160213210 box27768_3_gram28_run0_eq (run_from_eq row27768Orientation.signs 32 42 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6 box27768_3_gram28_run32_eq (run_from_eq row27768Orientation.signs 32 10 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182 box27768_3_gram28_run64_eq (box27768_3_gram28_run96_eq)))

private def box27768_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram28_run96 0 0 0 5 (124864017720410) false).map Grid.toRows)
private def box27768_3_gram28_left : Option (Grid 12) := box27768_3_gram28_leftRows.map Grid.ofRows
private theorem box27768_3_gram28_left_eq : splitChild? row27768Orientation.signs box27768_3_gram28_run96 0 0 0 5 (124864017720410) false = box27768_3_gram28_left := by decide +kernel

private def box27768_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram28_run96 0 0 0 5 (124864017720410) true).map Grid.toRows)
private def box27768_3_gram28_right : Option (Grid 12) := box27768_3_gram28_rightRows.map Grid.ofRows
private theorem box27768_3_gram28_right_eq : splitChild? row27768Orientation.signs box27768_3_gram28_run96 0 0 0 5 (124864017720410) true = box27768_3_gram28_right := by decide +kernel

private def box27768_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram28_left.bind (run row27768Orientation.signs 9 0x86b996b898b686a58593a621965061505310))).map Grid.toRows)
private def box27768_3_gram29_run0 : Option (Grid 12) := box27768_3_gram29_run0Rows.map Grid.ofRows
private theorem box27768_3_gram29_run0_eq : (box27768_3_gram28_left.bind (run row27768Orientation.signs 9 0x86b996b898b686a58593a621965061505310)) = box27768_3_gram29_run0 := by decide +kernel

private theorem box27768_3_gram29_run : box27768_3_gram28_left.bind (run row27768Orientation.signs 9 0x86b996b898b686a58593a621965061505310) = box27768_3_gram29_run0 :=
  box27768_3_gram29_run0_eq

def box27768_3_gram29 : Tree 12 := .close 9 0x86b996b898b686a58593a621965061505310
private theorem box27768_3_gram29_checked : box27768_3_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram29_run (by decide +kernel)

private def box27768_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram28_right.bind (run row27768Orientation.signs 20 0x409898b6847686a585939053983287a182a14051a621762180218490965092506150954053105210))).map Grid.toRows)
private def box27768_3_gram30_run0 : Option (Grid 12) := box27768_3_gram30_run0Rows.map Grid.ofRows
private theorem box27768_3_gram30_run0_eq : (box27768_3_gram28_right.bind (run row27768Orientation.signs 20 0x409898b6847686a585939053983287a182a14051a621762180218490965092506150954053105210)) = box27768_3_gram30_run0 := by decide +kernel

private theorem box27768_3_gram30_run : box27768_3_gram28_right.bind (run row27768Orientation.signs 20 0x409898b6847686a585939053983287a182a14051a621762180218490965092506150954053105210) = box27768_3_gram30_run0 :=
  box27768_3_gram30_run0_eq

def box27768_3_gram30 : Tree 12 := .close 20 0x409898b6847686a585939053983287a182a14051a621762180218490965092506150954053105210
private theorem box27768_3_gram30_checked : box27768_3_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram30_run (by decide +kernel)

def box27768_3_gram28 : Tree 12 := .split 106 0x86b996b898b686a5859381936182983282a1a621802160219650615096b898b682b686a5859381936182983282a1a62160219650615096b898b682b686a5859381936182a62160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b898b682b66182862160219650615096b882b6618286216021615082b6618286216021615082b6618286216021615082b6618286216021615082b661826072702160216150864082b684a5b264859386726072983282a17081a271425192317621802160213210 0 5 (124864017720410) box27768_3_gram29 box27768_3_gram30
private theorem box27768_3_gram28_checked : box27768_3_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram28_run box27768_3_gram28_left_eq box27768_3_gram28_right_eq box27768_3_gram29_checked box27768_3_gram30_checked

def box27768_3_gram26 : Tree 12 := .split 37 0xa480954084a59154a054b59390538490a4806150954084a5a0548593905398326021849092506150954084a58593905376429832a4509250915095409053425140516021954053105210 1 2 (33485877725758) box27768_3_gram27 box27768_3_gram28
private theorem box27768_3_gram26_checked : box27768_3_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram26_run box27768_3_gram26_left_eq box27768_3_gram26_right_eq box27768_3_gram27_checked box27768_3_gram28_checked

private def box27768_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram25_right.bind (run row27768Orientation.signs 32 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053804350436072a08170815341403184a04390a98095409830a095954390438043534184a0a4904390a980431084a5a0548593a95390534051a450435095405310))).map Grid.toRows)
private def box27768_3_gram31_run0 : Option (Grid 12) := box27768_3_gram31_run0Rows.map Grid.ofRows
private theorem box27768_3_gram31_run0_eq : (box27768_3_gram25_right.bind (run row27768Orientation.signs 32 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053804350436072a08170815341403184a04390a98095409830a095954390438043534184a0a4904390a980431084a5a0548593a95390534051a450435095405310)) = box27768_3_gram31_run0 := by decide +kernel

private def box27768_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram31_run0.bind (run row27768Orientation.signs 32 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053))).map Grid.toRows)
private def box27768_3_gram31_run32 : Option (Grid 12) := box27768_3_gram31_run32Rows.map Grid.ofRows
private theorem box27768_3_gram31_run32_eq : (box27768_3_gram31_run0.bind (run row27768Orientation.signs 32 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053)) = box27768_3_gram31_run32 := by decide +kernel

private def box27768_3_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram31_run32.bind (run row27768Orientation.signs 8 0x648086b996b898b66084984380436072))).map Grid.toRows)
private def box27768_3_gram31_run64 : Option (Grid 12) := box27768_3_gram31_run64Rows.map Grid.ofRows
private theorem box27768_3_gram31_run64_eq : (box27768_3_gram31_run32.bind (run row27768Orientation.signs 8 0x648086b996b898b66084984380436072)) = box27768_3_gram31_run64 := by decide +kernel

private theorem box27768_3_gram31_run : box27768_3_gram25_right.bind (run row27768Orientation.signs 72 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053804350436072a08170815341403184a04390a98095409830a095954390438043534184a0a4904390a980431084a5a0548593a95390534051a450435095405310) = box27768_3_gram31_run64 :=
  run_from_eq row27768Orientation.signs 32 40 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053804350436072a08170815341403184a04390a98095409830a095954390438043534184a0a4904390a980431084a5a0548593a95390534051a450435095405310 box27768_3_gram31_run0_eq (run_from_eq row27768Orientation.signs 32 8 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053 box27768_3_gram31_run32_eq (box27768_3_gram31_run64_eq))

def box27768_3_gram31 : Tree 12 := .close 72 0x648086b996b898b6608498438043607284a08490439096508640431086b996b8a0957084608490539843804350436072a08170815341403184a084904390a9809650984086409540a095608484939053804350436072a08170815341403184a04390a98095409830a095954390438043534184a0a4904390a980431084a5a0548593a95390534051a450435095405310
private theorem box27768_3_gram31_checked : box27768_3_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram31_run (by decide +kernel)

def box27768_3_gram25 : Tree 12 := .split 12 0xa081a0218021a983a083983282a1a271a321925052103210 0 5 (136349961869815) box27768_3_gram26 box27768_3_gram31
private theorem box27768_3_gram25_checked : box27768_3_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram25_run box27768_3_gram25_left_eq box27768_3_gram25_right_eq box27768_3_gram26_checked box27768_3_gram31_checked

private def box27768_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram24_right.bind (run row27768Orientation.signs 6 0x732173a252a18271a3213210))).map Grid.toRows)
private def box27768_3_gram32_run0 : Option (Grid 12) := box27768_3_gram32_run0Rows.map Grid.ofRows
private theorem box27768_3_gram32_run0_eq : (box27768_3_gram24_right.bind (run row27768Orientation.signs 6 0x732173a252a18271a3213210)) = box27768_3_gram32_run0 := by decide +kernel

private theorem box27768_3_gram32_run : box27768_3_gram24_right.bind (run row27768Orientation.signs 6 0x732173a252a18271a3213210) = box27768_3_gram32_run0 :=
  box27768_3_gram32_run0_eq

private def box27768_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram32_run0 0 0 0 5 (136349961869815) false).map Grid.toRows)
private def box27768_3_gram32_left : Option (Grid 12) := box27768_3_gram32_leftRows.map Grid.ofRows
private theorem box27768_3_gram32_left_eq : splitChild? row27768Orientation.signs box27768_3_gram32_run0 0 0 0 5 (136349961869815) false = box27768_3_gram32_left := by decide +kernel

private def box27768_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram32_run0 0 0 0 5 (136349961869815) true).map Grid.toRows)
private def box27768_3_gram32_right : Option (Grid 12) := box27768_3_gram32_rightRows.map Grid.ofRows
private theorem box27768_3_gram32_right_eq : splitChild? row27768Orientation.signs box27768_3_gram32_run0 0 0 0 5 (136349961869815) true = box27768_3_gram32_right := by decide +kernel

private def box27768_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram32_left.bind (run row27768Orientation.signs 5 0x90537642405191505310))).map Grid.toRows)
private def box27768_3_gram33_run0 : Option (Grid 12) := box27768_3_gram33_run0Rows.map Grid.ofRows
private theorem box27768_3_gram33_run0_eq : (box27768_3_gram32_left.bind (run row27768Orientation.signs 5 0x90537642405191505310)) = box27768_3_gram33_run0 := by decide +kernel

private theorem box27768_3_gram33_run : box27768_3_gram32_left.bind (run row27768Orientation.signs 5 0x90537642405191505310) = box27768_3_gram33_run0 :=
  box27768_3_gram33_run0_eq

private def box27768_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram33_run0 0 0 1 2 (66801102863990) false).map Grid.toRows)
private def box27768_3_gram33_left : Option (Grid 12) := box27768_3_gram33_leftRows.map Grid.ofRows
private theorem box27768_3_gram33_left_eq : splitChild? row27768Orientation.signs box27768_3_gram33_run0 0 0 1 2 (66801102863990) false = box27768_3_gram33_left := by decide +kernel

private def box27768_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram33_run0 0 0 1 2 (66801102863990) true).map Grid.toRows)
private def box27768_3_gram33_right : Option (Grid 12) := box27768_3_gram33_rightRows.map Grid.ofRows
private theorem box27768_3_gram33_right_eq : splitChild? row27768Orientation.signs box27768_3_gram33_run0 0 0 1 2 (66801102863990) true = box27768_3_gram33_right := by decide +kernel

private def box27768_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram33_left.bind (run row27768Orientation.signs 20 0x826186b996b8618798b682b68671762196509640b26461526052983282a1a2719231602152103210))).map Grid.toRows)
private def box27768_3_gram34_run0 : Option (Grid 12) := box27768_3_gram34_run0Rows.map Grid.ofRows
private theorem box27768_3_gram34_run0_eq : (box27768_3_gram33_left.bind (run row27768Orientation.signs 20 0x826186b996b8618798b682b68671762196509640b26461526052983282a1a2719231602152103210)) = box27768_3_gram34_run0 := by decide +kernel

private theorem box27768_3_gram34_run : box27768_3_gram33_left.bind (run row27768Orientation.signs 20 0x826186b996b8618798b682b68671762196509640b26461526052983282a1a2719231602152103210) = box27768_3_gram34_run0 :=
  box27768_3_gram34_run0_eq

def box27768_3_gram34 : Tree 12 := .close 20 0x826186b996b8618798b682b68671762196509640b26461526052983282a1a2719231602152103210
private theorem box27768_3_gram34_checked : box27768_3_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram34_run (by decide +kernel)

private def box27768_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram33_right.bind (run row27768Orientation.signs 14 0x86b996b898b698328671762196407154615260527532923152103210))).map Grid.toRows)
private def box27768_3_gram35_run0 : Option (Grid 12) := box27768_3_gram35_run0Rows.map Grid.ofRows
private theorem box27768_3_gram35_run0_eq : (box27768_3_gram33_right.bind (run row27768Orientation.signs 14 0x86b996b898b698328671762196407154615260527532923152103210)) = box27768_3_gram35_run0 := by decide +kernel

private theorem box27768_3_gram35_run : box27768_3_gram33_right.bind (run row27768Orientation.signs 14 0x86b996b898b698328671762196407154615260527532923152103210) = box27768_3_gram35_run0 :=
  box27768_3_gram35_run0_eq

def box27768_3_gram35 : Tree 12 := .close 14 0x86b996b898b698328671762196407154615260527532923152103210
private theorem box27768_3_gram35_checked : box27768_3_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram35_run (by decide +kernel)

def box27768_3_gram33 : Tree 12 := .split 5 0x90537642405191505310 1 2 (66801102863990) box27768_3_gram34 box27768_3_gram35
private theorem box27768_3_gram33_checked : box27768_3_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram33_run box27768_3_gram33_left_eq box27768_3_gram33_right_eq box27768_3_gram34_checked box27768_3_gram35_checked

private def box27768_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram32_right.bind (run row27768Orientation.signs 32 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054904380439832867185718271843192317621a021439096409130431084a5a4757154859390536152605276429832753260514051923143509150954053105210))).map Grid.toRows)
private def box27768_3_gram36_run0 : Option (Grid 12) := box27768_3_gram36_run0Rows.map Grid.ofRows
private theorem box27768_3_gram36_run0_eq : (box27768_3_gram32_right.bind (run row27768Orientation.signs 32 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054904380439832867185718271843192317621a021439096409130431084a5a4757154859390536152605276429832753260514051923143509150954053105210)) = box27768_3_gram36_run0 := by decide +kernel

private def box27768_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram36_run0.bind (run row27768Orientation.signs 21 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054))).map Grid.toRows)
private def box27768_3_gram36_run32 : Option (Grid 12) := box27768_3_gram36_run32Rows.map Grid.ofRows
private theorem box27768_3_gram36_run32_eq : (box27768_3_gram36_run0.bind (run row27768Orientation.signs 21 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054)) = box27768_3_gram36_run32 := by decide +kernel

private theorem box27768_3_gram36_run : box27768_3_gram32_right.bind (run row27768Orientation.signs 53 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054904380439832867185718271843192317621a021439096409130431084a5a4757154859390536152605276429832753260514051923143509150954053105210) = box27768_3_gram36_run32 :=
  run_from_eq row27768Orientation.signs 32 21 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054904380439832867185718271843192317621a021439096409130431084a5a4757154859390536152605276429832753260514051923143509150954053105210 box27768_3_gram36_run0_eq (box27768_3_gram36_run32_eq)

def box27768_3_gram36 : Tree 12 := .close 53 0x90a8a09898b698a5a095a9548093804386717621a980a940954086b996b8618798b684a5a9749754a054904380439832867185718271843192317621a021439096409130431084a5a4757154859390536152605276429832753260514051923143509150954053105210
private theorem box27768_3_gram36_checked : box27768_3_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram36_run (by decide +kernel)

def box27768_3_gram32 : Tree 12 := .split 6 0x732173a252a18271a3213210 0 5 (136349961869815) box27768_3_gram33 box27768_3_gram36
private theorem box27768_3_gram32_checked : box27768_3_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram32_run box27768_3_gram32_left_eq box27768_3_gram32_right_eq box27768_3_gram33_checked box27768_3_gram36_checked

def box27768_3_gram24 : Tree 12 := .split 1 0x4051 1 2 (50143490294874) box27768_3_gram25 box27768_3_gram32
private theorem box27768_3_gram24_checked : box27768_3_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram24_run box27768_3_gram24_left_eq box27768_3_gram24_right_eq box27768_3_gram25_checked box27768_3_gram32_checked

private def box27768_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram23_right.bind (run row27768Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27768_3_gram37_run0 : Option (Grid 12) := box27768_3_gram37_run0Rows.map Grid.ofRows
private theorem box27768_3_gram37_run0_eq : (box27768_3_gram23_right.bind (run row27768Orientation.signs 1 0xa051)) = box27768_3_gram37_run0 := by decide +kernel

private theorem box27768_3_gram37_run : box27768_3_gram23_right.bind (run row27768Orientation.signs 1 0xa051) = box27768_3_gram37_run0 :=
  box27768_3_gram37_run0_eq

private def box27768_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram37_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box27768_3_gram37_left : Option (Grid 12) := box27768_3_gram37_leftRows.map Grid.ofRows
private theorem box27768_3_gram37_left_eq : splitChild? row27768Orientation.signs box27768_3_gram37_run0 0 0 1 2 (50143490294874) false = box27768_3_gram37_left := by decide +kernel

private def box27768_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_3_gram37_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box27768_3_gram37_right : Option (Grid 12) := box27768_3_gram37_rightRows.map Grid.ofRows
private theorem box27768_3_gram37_right_eq : splitChild? row27768Orientation.signs box27768_3_gram37_run0 0 0 1 2 (50143490294874) true = box27768_3_gram37_right := by decide +kernel

private def box27768_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram37_left.bind (run row27768Orientation.signs 28 0x4031439043104051435050a1a081405180a150a1a08181a0a180a095a9809830a983983280a1a0818021a083925382a152a1a271a3213210))).map Grid.toRows)
private def box27768_3_gram38_run0 : Option (Grid 12) := box27768_3_gram38_run0Rows.map Grid.ofRows
private theorem box27768_3_gram38_run0_eq : (box27768_3_gram37_left.bind (run row27768Orientation.signs 28 0x4031439043104051435050a1a081405180a150a1a08181a0a180a095a9809830a983983280a1a0818021a083925382a152a1a271a3213210)) = box27768_3_gram38_run0 := by decide +kernel

private theorem box27768_3_gram38_run : box27768_3_gram37_left.bind (run row27768Orientation.signs 28 0x4031439043104051435050a1a081405180a150a1a08181a0a180a095a9809830a983983280a1a0818021a083925382a152a1a271a3213210) = box27768_3_gram38_run0 :=
  box27768_3_gram38_run0_eq

def box27768_3_gram38 : Tree 12 := .close 28 0x4031439043104051435050a1a081405180a150a1a08181a0a180a095a9809830a983983280a1a0818021a083925382a152a1a271a3213210
private theorem box27768_3_gram38_checked : box27768_3_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27768_3_gram38_run (by decide +kernel)

private def box27768_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram37_right.bind (run row27768Orientation.signs 7 0x3041432143904251405152103210))).map Grid.toRows)
private def box27768_3_gram39_run0 : Option (Grid 12) := box27768_3_gram39_run0Rows.map Grid.ofRows
private theorem box27768_3_gram39_run0_eq : (box27768_3_gram37_right.bind (run row27768Orientation.signs 7 0x3041432143904251405152103210)) = box27768_3_gram39_run0 := by decide +kernel

private theorem box27768_3_gram39_run : box27768_3_gram37_right.bind (run row27768Orientation.signs 7 0x3041432143904251405152103210) = box27768_3_gram39_run0 :=
  box27768_3_gram39_run0_eq

def box27768_3_gram39 : Tree 12 := .close 7 0x3041432143904251405152103210
private theorem box27768_3_gram39_checked : box27768_3_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram39_run (by decide +kernel)

def box27768_3_gram37 : Tree 12 := .split 1 0xa051 1 2 (50143490294874) box27768_3_gram38 box27768_3_gram39
private theorem box27768_3_gram37_checked : box27768_3_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram37_run box27768_3_gram37_left_eq box27768_3_gram37_right_eq box27768_3_gram38_checked box27768_3_gram39_checked

def box27768_3_gram23 : Tree 12 := .split 2 0x82a7a271 0 5 (159321850168625) box27768_3_gram24 box27768_3_gram37
private theorem box27768_3_gram23_checked : box27768_3_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27768_3_gram23_run box27768_3_gram23_left_eq box27768_3_gram23_right_eq box27768_3_gram24_checked box27768_3_gram37_checked

private def box27768_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_3_gram22_right.bind (run row27768Orientation.signs 24 0x1053536252a15321502121305210321063a852a18671a6217621a321213032106152764252a1a2515021213052103210))).map Grid.toRows)
private def box27768_3_gram40_run0 : Option (Grid 12) := box27768_3_gram40_run0Rows.map Grid.ofRows
private theorem box27768_3_gram40_run0_eq : (box27768_3_gram22_right.bind (run row27768Orientation.signs 24 0x1053536252a15321502121305210321063a852a18671a6217621a321213032106152764252a1a2515021213052103210)) = box27768_3_gram40_run0 := by decide +kernel

private theorem box27768_3_gram40_run : box27768_3_gram22_right.bind (run row27768Orientation.signs 24 0x1053536252a15321502121305210321063a852a18671a6217621a321213032106152764252a1a2515021213052103210) = box27768_3_gram40_run0 :=
  box27768_3_gram40_run0_eq

def box27768_3_gram40 : Tree 12 := .close 24 0x1053536252a15321502121305210321063a852a18671a6217621a321213032106152764252a1a2515021213052103210
private theorem box27768_3_gram40_checked : box27768_3_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27768_3_gram40_run (by decide +kernel)

def box27768_3_gram22 : Tree 12 := .split 0 0x0 1 2 (83458715433106) box27768_3_gram23 box27768_3_gram40
theorem box27768_3_gram22_checked : box27768_3_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_3_gram22_run box27768_3_gram22_left_eq box27768_3_gram22_right_eq box27768_3_gram23_checked box27768_3_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
