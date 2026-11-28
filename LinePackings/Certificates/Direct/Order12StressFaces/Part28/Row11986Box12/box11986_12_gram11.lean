module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12.Bounds

/-! # Gram checks for row 11986 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_12_gram11_run : box11986_12_gram10_left.bind (run row11986Orientation.signs 0 0x0) = box11986_12_gram10_left :=
  run_from_zero row11986Orientation.signs 0 box11986_12_gram10_left

private def box11986_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram10_left 0 0 0 10 (136798223552811) false).map Grid.toRows)
private def box11986_12_gram11_left : Option (Grid 12) := box11986_12_gram11_leftRows.map Grid.ofRows
private theorem box11986_12_gram11_left_eq : splitChild? row11986Orientation.signs box11986_12_gram10_left 0 0 0 10 (136798223552811) false = box11986_12_gram11_left := by decide +kernel

private def box11986_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram10_left 0 0 0 10 (136798223552811) true).map Grid.toRows)
private def box11986_12_gram11_right : Option (Grid 12) := box11986_12_gram11_rightRows.map Grid.ofRows
private theorem box11986_12_gram11_right_eq : splitChild? row11986Orientation.signs box11986_12_gram10_left 0 0 0 10 (136798223552811) true = box11986_12_gram11_right := by decide +kernel

private theorem box11986_12_gram12_run : box11986_12_gram11_left.bind (run row11986Orientation.signs 0 0x0) = box11986_12_gram11_left :=
  run_from_zero row11986Orientation.signs 0 box11986_12_gram11_left

private def box11986_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram11_left 0 0 0 5 (64815669896464) false).map Grid.toRows)
private def box11986_12_gram12_left : Option (Grid 12) := box11986_12_gram12_leftRows.map Grid.ofRows
private theorem box11986_12_gram12_left_eq : splitChild? row11986Orientation.signs box11986_12_gram11_left 0 0 0 5 (64815669896464) false = box11986_12_gram12_left := by decide +kernel

private def box11986_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram11_left 0 0 0 5 (64815669896464) true).map Grid.toRows)
private def box11986_12_gram12_right : Option (Grid 12) := box11986_12_gram12_rightRows.map Grid.ofRows
private theorem box11986_12_gram12_right_eq : splitChild? row11986Orientation.signs box11986_12_gram11_left 0 0 0 5 (64815669896464) true = box11986_12_gram12_right := by decide +kernel

private def box11986_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_12_gram13_run0 : Option (Grid 12) := box11986_12_gram13_run0Rows.map Grid.ofRows
private theorem box11986_12_gram13_run0_eq : (box11986_12_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_12_gram13_run0 := by decide +kernel

private theorem box11986_12_gram13_run : box11986_12_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_12_gram13_run0 :=
  box11986_12_gram13_run0_eq

def box11986_12_gram13 : Tree 12 := .close 3 0x312021505130
private theorem box11986_12_gram13_checked : box11986_12_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram13_run (by decide +kernel)

private def box11986_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram12_right.bind (run row11986Orientation.signs 14 0x405154a070538271405154a021303210708581538053405121505130))).map Grid.toRows)
private def box11986_12_gram14_run0 : Option (Grid 12) := box11986_12_gram14_run0Rows.map Grid.ofRows
private theorem box11986_12_gram14_run0_eq : (box11986_12_gram12_right.bind (run row11986Orientation.signs 14 0x405154a070538271405154a021303210708581538053405121505130)) = box11986_12_gram14_run0 := by decide +kernel

private theorem box11986_12_gram14_run : box11986_12_gram12_right.bind (run row11986Orientation.signs 14 0x405154a070538271405154a021303210708581538053405121505130) = box11986_12_gram14_run0 :=
  box11986_12_gram14_run0_eq

private def box11986_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram14_run0 0 0 0 10 (100902060364897) false).map Grid.toRows)
private def box11986_12_gram14_left : Option (Grid 12) := box11986_12_gram14_leftRows.map Grid.ofRows
private theorem box11986_12_gram14_left_eq : splitChild? row11986Orientation.signs box11986_12_gram14_run0 0 0 0 10 (100902060364897) false = box11986_12_gram14_left := by decide +kernel

private def box11986_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram14_run0 0 0 0 10 (100902060364897) true).map Grid.toRows)
private def box11986_12_gram14_right : Option (Grid 12) := box11986_12_gram14_rightRows.map Grid.ofRows
private theorem box11986_12_gram14_right_eq : splitChild? row11986Orientation.signs box11986_12_gram14_run0 0 0 0 10 (100902060364897) true = box11986_12_gram14_right := by decide +kernel

private def box11986_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram14_left.bind (run row11986Orientation.signs 32 0x403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a04310403143a0a780a350a310))).map Grid.toRows)
private def box11986_12_gram15_run0 : Option (Grid 12) := box11986_12_gram15_run0Rows.map Grid.ofRows
private theorem box11986_12_gram15_run0_eq : (box11986_12_gram14_left.bind (run row11986Orientation.signs 32 0x403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a04310403143a0a780a350a310)) = box11986_12_gram15_run0 := by decide +kernel

private def box11986_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram15_run0.bind (run row11986Orientation.signs 4 0x403154a043504310))).map Grid.toRows)
private def box11986_12_gram15_run32 : Option (Grid 12) := box11986_12_gram15_run32Rows.map Grid.ofRows
private theorem box11986_12_gram15_run32_eq : (box11986_12_gram15_run0.bind (run row11986Orientation.signs 4 0x403154a043504310)) = box11986_12_gram15_run32 := by decide +kernel

private theorem box11986_12_gram15_run : box11986_12_gram14_left.bind (run row11986Orientation.signs 36 0x403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a04310403143a0a780a350a310) = box11986_12_gram15_run32 :=
  run_from_eq row11986Orientation.signs 32 4 0x403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a04310403143a0a780a350a310 box11986_12_gram15_run0_eq (box11986_12_gram15_run32_eq)

private def box11986_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram15_run32 0 0 0 5 (83929424102467) false).map Grid.toRows)
private def box11986_12_gram15_left : Option (Grid 12) := box11986_12_gram15_leftRows.map Grid.ofRows
private theorem box11986_12_gram15_left_eq : splitChild? row11986Orientation.signs box11986_12_gram15_run32 0 0 0 5 (83929424102467) false = box11986_12_gram15_left := by decide +kernel

private def box11986_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram15_run32 0 0 0 5 (83929424102467) true).map Grid.toRows)
private def box11986_12_gram15_right : Option (Grid 12) := box11986_12_gram15_rightRows.map Grid.ofRows
private theorem box11986_12_gram15_right_eq : splitChild? row11986Orientation.signs box11986_12_gram15_run32 0 0 0 5 (83929424102467) true = box11986_12_gram15_right := by decide +kernel

private def box11986_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram15_left.bind (run row11986Orientation.signs 2 0x30414350))).map Grid.toRows)
private def box11986_12_gram16_run0 : Option (Grid 12) := box11986_12_gram16_run0Rows.map Grid.ofRows
private theorem box11986_12_gram16_run0_eq : (box11986_12_gram15_left.bind (run row11986Orientation.signs 2 0x30414350)) = box11986_12_gram16_run0 := by decide +kernel

private theorem box11986_12_gram16_run : box11986_12_gram15_left.bind (run row11986Orientation.signs 2 0x30414350) = box11986_12_gram16_run0 :=
  box11986_12_gram16_run0_eq

def box11986_12_gram16 : Tree 12 := .close 2 0x30414350
private theorem box11986_12_gram16_checked : box11986_12_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram16_run (by decide +kernel)

private def box11986_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram15_right.bind (run row11986Orientation.signs 32 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a75384539172907290629271a341403184a054a0817043507130213043107285a87591848073a753845382538153705381436072a341403184a054a0a35043503250a150215051304310))).map Grid.toRows)
private def box11986_12_gram17_run0 : Option (Grid 12) := box11986_12_gram17_run0Rows.map Grid.ofRows
private theorem box11986_12_gram17_run0_eq : (box11986_12_gram15_right.bind (run row11986Orientation.signs 32 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a75384539172907290629271a341403184a054a0817043507130213043107285a87591848073a753845382538153705381436072a341403184a054a0a35043503250a150215051304310)) = box11986_12_gram17_run0 := by decide +kernel

private def box11986_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram17_run0.bind (run row11986Orientation.signs 32 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a7538453917290729062))).map Grid.toRows)
private def box11986_12_gram17_run32 : Option (Grid 12) := box11986_12_gram17_run32Rows.map Grid.ofRows
private theorem box11986_12_gram17_run32_eq : (box11986_12_gram17_run0.bind (run row11986Orientation.signs 32 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a7538453917290729062)) = box11986_12_gram17_run32 := by decide +kernel

private def box11986_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram17_run32.bind (run row11986Orientation.signs 26 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341))).map Grid.toRows)
private def box11986_12_gram17_run64 : Option (Grid 12) := box11986_12_gram17_run64Rows.map Grid.ofRows
private theorem box11986_12_gram17_run64_eq : (box11986_12_gram17_run32.bind (run row11986Orientation.signs 26 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341)) = box11986_12_gram17_run64 := by decide +kernel

private theorem box11986_12_gram17_run : box11986_12_gram15_right.bind (run row11986Orientation.signs 90 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a75384539172907290629271a341403184a054a0817043507130213043107285a87591848073a753845382538153705381436072a341403184a054a0a35043503250a150215051304310) = box11986_12_gram17_run64 :=
  run_from_eq row11986Orientation.signs 32 58 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a75384539172907290629271a341403184a054a0817043507130213043107285a87591848073a753845382538153705381436072a341403184a054a0a35043503250a150215051304310 box11986_12_gram17_run0_eq (run_from_eq row11986Orientation.signs 32 26 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a7538453917290729062 box11986_12_gram17_run32_eq (box11986_12_gram17_run64_eq))

def box11986_12_gram17 : Tree 12 := .close 90 0x50a4a084403184a054a08490548043504310a875a084a7539052a341403154a08490435095404310a8759084a75390629271a341403184a054a084909780435043106095a87591849084a7536592917290729271a341403184a054a08490958043504310a87591849084a75384539172907290629271a341403184a054a0817043507130213043107285a87591848073a753845382538153705381436072a341403184a054a0a35043503250a150215051304310
private theorem box11986_12_gram17_checked : box11986_12_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram17_run (by decide +kernel)

def box11986_12_gram15 : Tree 12 := .split 36 0x403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a043504310403154a04310403143a0a780a350a310 0 5 (83929424102467) box11986_12_gram16 box11986_12_gram17
private theorem box11986_12_gram15_checked : box11986_12_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram15_run box11986_12_gram15_left_eq box11986_12_gram15_right_eq box11986_12_gram16_checked box11986_12_gram17_checked

private def box11986_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram14_right.bind (run row11986Orientation.signs 7 0x50a45430431040a5405154a051a0))).map Grid.toRows)
private def box11986_12_gram18_run0 : Option (Grid 12) := box11986_12_gram18_run0Rows.map Grid.ofRows
private theorem box11986_12_gram18_run0_eq : (box11986_12_gram14_right.bind (run row11986Orientation.signs 7 0x50a45430431040a5405154a051a0)) = box11986_12_gram18_run0 := by decide +kernel

private theorem box11986_12_gram18_run : box11986_12_gram14_right.bind (run row11986Orientation.signs 7 0x50a45430431040a5405154a051a0) = box11986_12_gram18_run0 :=
  box11986_12_gram18_run0_eq

def box11986_12_gram18 : Tree 12 := .close 7 0x50a45430431040a5405154a051a0
private theorem box11986_12_gram18_checked : box11986_12_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram18_run (by decide +kernel)

def box11986_12_gram14 : Tree 12 := .split 14 0x405154a070538271405154a021303210708581538053405121505130 0 10 (100902060364897) box11986_12_gram15 box11986_12_gram18
private theorem box11986_12_gram14_checked : box11986_12_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram14_run box11986_12_gram14_left_eq box11986_12_gram14_right_eq box11986_12_gram15_checked box11986_12_gram18_checked

def box11986_12_gram12 : Tree 12 := .split 0 0x0 0 5 (64815669896464) box11986_12_gram13 box11986_12_gram14
private theorem box11986_12_gram12_checked : box11986_12_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram12_run box11986_12_gram12_left_eq box11986_12_gram12_right_eq box11986_12_gram13_checked box11986_12_gram14_checked

private theorem box11986_12_gram19_run : box11986_12_gram11_right.bind (run row11986Orientation.signs 0 0x0) = box11986_12_gram11_right :=
  run_from_zero row11986Orientation.signs 0 box11986_12_gram11_right

private def box11986_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram11_right 0 0 0 5 (64815669896464) false).map Grid.toRows)
private def box11986_12_gram19_left : Option (Grid 12) := box11986_12_gram19_leftRows.map Grid.ofRows
private theorem box11986_12_gram19_left_eq : splitChild? row11986Orientation.signs box11986_12_gram11_right 0 0 0 5 (64815669896464) false = box11986_12_gram19_left := by decide +kernel

private def box11986_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram11_right 0 0 0 5 (64815669896464) true).map Grid.toRows)
private def box11986_12_gram19_right : Option (Grid 12) := box11986_12_gram19_rightRows.map Grid.ofRows
private theorem box11986_12_gram19_right_eq : splitChild? row11986Orientation.signs box11986_12_gram11_right 0 0 0 5 (64815669896464) true = box11986_12_gram19_right := by decide +kernel

private def box11986_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram19_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_12_gram20_run0 : Option (Grid 12) := box11986_12_gram20_run0Rows.map Grid.ofRows
private theorem box11986_12_gram20_run0_eq : (box11986_12_gram19_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_12_gram20_run0 := by decide +kernel

private theorem box11986_12_gram20_run : box11986_12_gram19_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_12_gram20_run0 :=
  box11986_12_gram20_run0_eq

def box11986_12_gram20 : Tree 12 := .close 2 0xa0515130
private theorem box11986_12_gram20_checked : box11986_12_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box11986_12_gram20_run (by decide +kernel)

private def box11986_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram19_right.bind (run row11986Orientation.signs 13 0x50a4a0515130541040a550a14031a150541040a5a051a1505130))).map Grid.toRows)
private def box11986_12_gram21_run0 : Option (Grid 12) := box11986_12_gram21_run0Rows.map Grid.ofRows
private theorem box11986_12_gram21_run0_eq : (box11986_12_gram19_right.bind (run row11986Orientation.signs 13 0x50a4a0515130541040a550a14031a150541040a5a051a1505130)) = box11986_12_gram21_run0 := by decide +kernel

private theorem box11986_12_gram21_run : box11986_12_gram19_right.bind (run row11986Orientation.signs 13 0x50a4a0515130541040a550a14031a150541040a5a051a1505130) = box11986_12_gram21_run0 :=
  box11986_12_gram21_run0_eq

def box11986_12_gram21 : Tree 12 := .close 13 0x50a4a0515130541040a550a14031a150541040a5a051a1505130
private theorem box11986_12_gram21_checked : box11986_12_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box11986_12_gram21_run (by decide +kernel)

def box11986_12_gram19 : Tree 12 := .split 0 0x0 0 5 (64815669896464) box11986_12_gram20 box11986_12_gram21
private theorem box11986_12_gram19_checked : box11986_12_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box11986_12_gram19_run box11986_12_gram19_left_eq box11986_12_gram19_right_eq box11986_12_gram20_checked box11986_12_gram21_checked

def box11986_12_gram11 : Tree 12 := .split 0 0x0 0 10 (136798223552811) box11986_12_gram12 box11986_12_gram19
theorem box11986_12_gram11_checked : box11986_12_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box11986_12_gram11_run box11986_12_gram11_left_eq box11986_12_gram11_right_eq box11986_12_gram12_checked box11986_12_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
