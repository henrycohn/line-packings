module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27973_4_start : Option (Grid 12) := box27973_4_startRows.map Grid.ofRows
private theorem box27973_4_start_eq : (some (angleStart row27973Pattern row27973Cuts (205635062673177, 206004498580110))) = box27973_4_start := by decide +kernel

private def box27973_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_start.bind (run row27973Orientation.signs 4 0x321043606042b781))).map Grid.toRows)
private def box27973_4_gram0_run0 : Option (Grid 12) := box27973_4_gram0_run0Rows.map Grid.ofRows
private theorem box27973_4_gram0_run0_eq : (box27973_4_start.bind (run row27973Orientation.signs 4 0x321043606042b781)) = box27973_4_gram0_run0 := by decide +kernel

private theorem box27973_4_gram0_run : box27973_4_start.bind (run row27973Orientation.signs 4 0x321043606042b781) = box27973_4_gram0_run0 :=
  box27973_4_gram0_run0_eq

private def box27973_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram0_run0 0 0 1 9 (114756288986714) false).map Grid.toRows)
private def box27973_4_gram0_left : Option (Grid 12) := box27973_4_gram0_leftRows.map Grid.ofRows
private theorem box27973_4_gram0_left_eq : splitChild? row27973Orientation.signs box27973_4_gram0_run0 0 0 1 9 (114756288986714) false = box27973_4_gram0_left := by decide +kernel

private def box27973_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram0_run0 0 0 1 9 (114756288986714) true).map Grid.toRows)
private def box27973_4_gram0_right : Option (Grid 12) := box27973_4_gram0_rightRows.map Grid.ofRows
private theorem box27973_4_gram0_right_eq : splitChild? row27973Orientation.signs box27973_4_gram0_run0 0 0 1 9 (114756288986714) true = box27973_4_gram0_right := by decide +kernel

private theorem box27973_4_gram1_run : box27973_4_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_4_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_4_gram0_left

private def box27973_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram0_left 0 0 5 9 (-102130620285442) false).map Grid.toRows)
private def box27973_4_gram1_left : Option (Grid 12) := box27973_4_gram1_leftRows.map Grid.ofRows
private theorem box27973_4_gram1_left_eq : splitChild? row27973Orientation.signs box27973_4_gram0_left 0 0 5 9 (-102130620285442) false = box27973_4_gram1_left := by decide +kernel

private def box27973_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram0_left 0 0 5 9 (-102130620285442) true).map Grid.toRows)
private def box27973_4_gram1_right : Option (Grid 12) := box27973_4_gram1_rightRows.map Grid.ofRows
private theorem box27973_4_gram1_right_eq : splitChild? row27973Orientation.signs box27973_4_gram0_left 0 0 5 9 (-102130620285442) true = box27973_4_gram1_right := by decide +kernel

private def box27973_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram1_left.bind (run row27973Orientation.signs 9 0x514242512130321021542130529692409465))).map Grid.toRows)
private def box27973_4_gram2_run0 : Option (Grid 12) := box27973_4_gram2_run0Rows.map Grid.ofRows
private theorem box27973_4_gram2_run0_eq : (box27973_4_gram1_left.bind (run row27973Orientation.signs 9 0x514242512130321021542130529692409465)) = box27973_4_gram2_run0 := by decide +kernel

private theorem box27973_4_gram2_run : box27973_4_gram1_left.bind (run row27973Orientation.signs 9 0x514242512130321021542130529692409465) = box27973_4_gram2_run0 :=
  box27973_4_gram2_run0_eq

def box27973_4_gram2 : Tree 12 := .close 9 0x514242512130321021542130529692409465
private theorem box27973_4_gram2_checked : box27973_4_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27973_4_gram2_run (by decide +kernel)

private theorem box27973_4_gram3_run : box27973_4_gram1_right.bind (run row27973Orientation.signs 0 0x0) = box27973_4_gram1_right :=
  run_from_zero row27973Orientation.signs 0 box27973_4_gram1_right

private def box27973_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram1_right 0 0 1 9 (69132184190016) false).map Grid.toRows)
private def box27973_4_gram3_left : Option (Grid 12) := box27973_4_gram3_leftRows.map Grid.ofRows
private theorem box27973_4_gram3_left_eq : splitChild? row27973Orientation.signs box27973_4_gram1_right 0 0 1 9 (69132184190016) false = box27973_4_gram3_left := by decide +kernel

private def box27973_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram1_right 0 0 1 9 (69132184190016) true).map Grid.toRows)
private def box27973_4_gram3_right : Option (Grid 12) := box27973_4_gram3_rightRows.map Grid.ofRows
private theorem box27973_4_gram3_right_eq : splitChild? row27973Orientation.signs box27973_4_gram1_right 0 0 1 9 (69132184190016) true = box27973_4_gram3_right := by decide +kernel

private def box27973_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram3_left.bind (run row27973Orientation.signs 10 0x95b19541b19894a78193918398b197b198319731))).map Grid.toRows)
private def box27973_4_gram4_run0 : Option (Grid 12) := box27973_4_gram4_run0Rows.map Grid.ofRows
private theorem box27973_4_gram4_run0_eq : (box27973_4_gram3_left.bind (run row27973Orientation.signs 10 0x95b19541b19894a78193918398b197b198319731)) = box27973_4_gram4_run0 := by decide +kernel

private theorem box27973_4_gram4_run : box27973_4_gram3_left.bind (run row27973Orientation.signs 10 0x95b19541b19894a78193918398b197b198319731) = box27973_4_gram4_run0 :=
  box27973_4_gram4_run0_eq

def box27973_4_gram4 : Tree 12 := .close 10 0x95b19541b19894a78193918398b197b198319731
private theorem box27973_4_gram4_checked : box27973_4_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27973_4_gram4_run (by decide +kernel)

private def box27973_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram3_right.bind (run row27973Orientation.signs 2 0x98b19031))).map Grid.toRows)
private def box27973_4_gram5_run0 : Option (Grid 12) := box27973_4_gram5_run0Rows.map Grid.ofRows
private theorem box27973_4_gram5_run0_eq : (box27973_4_gram3_right.bind (run row27973Orientation.signs 2 0x98b19031)) = box27973_4_gram5_run0 := by decide +kernel

private theorem box27973_4_gram5_run : box27973_4_gram3_right.bind (run row27973Orientation.signs 2 0x98b19031) = box27973_4_gram5_run0 :=
  box27973_4_gram5_run0_eq

private def box27973_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram5_run0 0 0 5 9 (-60557087261564) false).map Grid.toRows)
private def box27973_4_gram5_left : Option (Grid 12) := box27973_4_gram5_leftRows.map Grid.ofRows
private theorem box27973_4_gram5_left_eq : splitChild? row27973Orientation.signs box27973_4_gram5_run0 0 0 5 9 (-60557087261564) false = box27973_4_gram5_left := by decide +kernel

private def box27973_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram5_run0 0 0 5 9 (-60557087261564) true).map Grid.toRows)
private def box27973_4_gram5_right : Option (Grid 12) := box27973_4_gram5_rightRows.map Grid.ofRows
private theorem box27973_4_gram5_right_eq : splitChild? row27973Orientation.signs box27973_4_gram5_run0 0 0 5 9 (-60557087261564) true = box27973_4_gram5_right := by decide +kernel

private def box27973_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram5_left.bind (run row27973Orientation.signs 6 0x52969240a6b5b695a3959451))).map Grid.toRows)
private def box27973_4_gram6_run0 : Option (Grid 12) := box27973_4_gram6_run0Rows.map Grid.ofRows
private theorem box27973_4_gram6_run0_eq : (box27973_4_gram5_left.bind (run row27973Orientation.signs 6 0x52969240a6b5b695a3959451)) = box27973_4_gram6_run0 := by decide +kernel

private theorem box27973_4_gram6_run : box27973_4_gram5_left.bind (run row27973Orientation.signs 6 0x52969240a6b5b695a3959451) = box27973_4_gram6_run0 :=
  box27973_4_gram6_run0_eq

private def box27973_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram6_run0 0 0 1 9 (91944236588365) false).map Grid.toRows)
private def box27973_4_gram6_left : Option (Grid 12) := box27973_4_gram6_leftRows.map Grid.ofRows
private theorem box27973_4_gram6_left_eq : splitChild? row27973Orientation.signs box27973_4_gram6_run0 0 0 1 9 (91944236588365) false = box27973_4_gram6_left := by decide +kernel

private def box27973_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram6_run0 0 0 1 9 (91944236588365) true).map Grid.toRows)
private def box27973_4_gram6_right : Option (Grid 12) := box27973_4_gram6_rightRows.map Grid.ofRows
private theorem box27973_4_gram6_right_eq : splitChild? row27973Orientation.signs box27973_4_gram6_run0 0 0 1 9 (91944236588365) true = box27973_4_gram6_right := by decide +kernel

private def box27973_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram6_left.bind (run row27973Orientation.signs 31 0x40a9a0b890b8b096a072946080b960b9a296b09660836042b09170914091b081983180319460924086b997a481936093604298b180914091945198319031))).map Grid.toRows)
private def box27973_4_gram7_run0 : Option (Grid 12) := box27973_4_gram7_run0Rows.map Grid.ofRows
private theorem box27973_4_gram7_run0_eq : (box27973_4_gram6_left.bind (run row27973Orientation.signs 31 0x40a9a0b890b8b096a072946080b960b9a296b09660836042b09170914091b081983180319460924086b997a481936093604298b180914091945198319031)) = box27973_4_gram7_run0 := by decide +kernel

private theorem box27973_4_gram7_run : box27973_4_gram6_left.bind (run row27973Orientation.signs 31 0x40a9a0b890b8b096a072946080b960b9a296b09660836042b09170914091b081983180319460924086b997a481936093604298b180914091945198319031) = box27973_4_gram7_run0 :=
  box27973_4_gram7_run0_eq

def box27973_4_gram7 : Tree 12 := .close 31 0x40a9a0b890b8b096a072946080b960b9a296b09660836042b09170914091b081983180319460924086b997a481936093604298b180914091945198319031
private theorem box27973_4_gram7_checked : box27973_4_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27973_4_gram7_run (by decide +kernel)

private def box27973_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram6_right.bind (run row27973Orientation.signs 32 0xa0b8b096a096a6b5a095a053a07260427091409150615341b690619094604360613060b9a296b06597a45062604240919460924060b9b06560434391b0918091509194519031))).map Grid.toRows)
private def box27973_4_gram8_run0 : Option (Grid 12) := box27973_4_gram8_run0Rows.map Grid.ofRows
private theorem box27973_4_gram8_run0_eq : (box27973_4_gram6_right.bind (run row27973Orientation.signs 32 0xa0b8b096a096a6b5a095a053a07260427091409150615341b690619094604360613060b9a296b06597a45062604240919460924060b9b06560434391b0918091509194519031)) = box27973_4_gram8_run0 := by decide +kernel

private def box27973_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram8_run0.bind (run row27973Orientation.signs 3 0xa0b8b096a096))).map Grid.toRows)
private def box27973_4_gram8_run32 : Option (Grid 12) := box27973_4_gram8_run32Rows.map Grid.ofRows
private theorem box27973_4_gram8_run32_eq : (box27973_4_gram8_run0.bind (run row27973Orientation.signs 3 0xa0b8b096a096)) = box27973_4_gram8_run32 := by decide +kernel

private theorem box27973_4_gram8_run : box27973_4_gram6_right.bind (run row27973Orientation.signs 35 0xa0b8b096a096a6b5a095a053a07260427091409150615341b690619094604360613060b9a296b06597a45062604240919460924060b9b06560434391b0918091509194519031) = box27973_4_gram8_run32 :=
  run_from_eq row27973Orientation.signs 32 3 0xa0b8b096a096a6b5a095a053a07260427091409150615341b690619094604360613060b9a296b06597a45062604240919460924060b9b06560434391b0918091509194519031 box27973_4_gram8_run0_eq (box27973_4_gram8_run32_eq)

def box27973_4_gram8 : Tree 12 := .close 35 0xa0b8b096a096a6b5a095a053a07260427091409150615341b690619094604360613060b9a296b06597a45062604240919460924060b9b06560434391b0918091509194519031
private theorem box27973_4_gram8_checked : box27973_4_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27973_4_gram8_run (by decide +kernel)

def box27973_4_gram6 : Tree 12 := .split 6 0x52969240a6b5b695a3959451 1 9 (91944236588365) box27973_4_gram7 box27973_4_gram8
private theorem box27973_4_gram6_checked : box27973_4_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27973_4_gram6_run box27973_4_gram6_left_eq box27973_4_gram6_right_eq box27973_4_gram7_checked box27973_4_gram8_checked

private def box27973_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_4_gram9_run0 : Option (Grid 12) := box27973_4_gram9_run0Rows.map Grid.ofRows
private theorem box27973_4_gram9_run0_eq : (box27973_4_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_4_gram9_run0 := by decide +kernel

private theorem box27973_4_gram9_run : box27973_4_gram5_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_4_gram9_run0 :=
  box27973_4_gram9_run0_eq

def box27973_4_gram9 : Tree 12 := .close 2 0xb596b695
private theorem box27973_4_gram9_checked : box27973_4_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27973_4_gram9_run (by decide +kernel)

def box27973_4_gram5 : Tree 12 := .split 2 0x98b19031 5 9 (-60557087261564) box27973_4_gram6 box27973_4_gram9
private theorem box27973_4_gram5_checked : box27973_4_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27973_4_gram5_run box27973_4_gram5_left_eq box27973_4_gram5_right_eq box27973_4_gram6_checked box27973_4_gram9_checked

def box27973_4_gram3 : Tree 12 := .split 0 0x0 1 9 (69132184190016) box27973_4_gram4 box27973_4_gram5
private theorem box27973_4_gram3_checked : box27973_4_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_4_gram3_run box27973_4_gram3_left_eq box27973_4_gram3_right_eq box27973_4_gram4_checked box27973_4_gram5_checked

def box27973_4_gram1 : Tree 12 := .split 0 0x0 5 9 (-102130620285442) box27973_4_gram2 box27973_4_gram3
private theorem box27973_4_gram1_checked : box27973_4_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_4_gram1_run box27973_4_gram1_left_eq box27973_4_gram1_right_eq box27973_4_gram2_checked box27973_4_gram3_checked

private def box27973_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram0_right.bind (run row27973Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box27973_4_gram10_run0 : Option (Grid 12) := box27973_4_gram10_run0Rows.map Grid.ofRows
private theorem box27973_4_gram10_run0_eq : (box27973_4_gram0_right.bind (run row27973Orientation.signs 1 0x98b1)) = box27973_4_gram10_run0 := by decide +kernel

private theorem box27973_4_gram10_run : box27973_4_gram0_right.bind (run row27973Orientation.signs 1 0x98b1) = box27973_4_gram10_run0 :=
  box27973_4_gram10_run0_eq

private def box27973_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram10_run0 0 0 5 9 (-69566030331738) false).map Grid.toRows)
private def box27973_4_gram10_left : Option (Grid 12) := box27973_4_gram10_leftRows.map Grid.ofRows
private theorem box27973_4_gram10_left_eq : splitChild? row27973Orientation.signs box27973_4_gram10_run0 0 0 5 9 (-69566030331738) false = box27973_4_gram10_left := by decide +kernel

private def box27973_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_4_gram10_run0 0 0 5 9 (-69566030331738) true).map Grid.toRows)
private def box27973_4_gram10_right : Option (Grid 12) := box27973_4_gram10_rightRows.map Grid.ofRows
private theorem box27973_4_gram10_right_eq : splitChild? row27973Orientation.signs box27973_4_gram10_run0 0 0 5 9 (-69566030331738) true = box27973_4_gram10_right := by decide +kernel

private def box27973_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram10_left.bind (run row27973Orientation.signs 31 0x6532524153212130321021545263425152415321213032105296215452434352924032402130529643919431436092403240604343919451943190319153))).map Grid.toRows)
private def box27973_4_gram11_run0 : Option (Grid 12) := box27973_4_gram11_run0Rows.map Grid.ofRows
private theorem box27973_4_gram11_run0_eq : (box27973_4_gram10_left.bind (run row27973Orientation.signs 31 0x6532524153212130321021545263425152415321213032105296215452434352924032402130529643919431436092403240604343919451943190319153)) = box27973_4_gram11_run0 := by decide +kernel

private theorem box27973_4_gram11_run : box27973_4_gram10_left.bind (run row27973Orientation.signs 31 0x6532524153212130321021545263425152415321213032105296215452434352924032402130529643919431436092403240604343919451943190319153) = box27973_4_gram11_run0 :=
  box27973_4_gram11_run0_eq

def box27973_4_gram11 : Tree 12 := .close 31 0x6532524153212130321021545263425152415321213032105296215452434352924032402130529643919431436092403240604343919451943190319153
private theorem box27973_4_gram11_checked : box27973_4_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27973_4_gram11_run (by decide +kernel)

private def box27973_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram10_right.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b143618061613095b64386b695b495b3956195608386b1b461846180619431436095b6b695a3956195b3656083915386b1806195b6b695619586b186b995b6b6956195))).map Grid.toRows)
private def box27973_4_gram12_run0 : Option (Grid 12) := box27973_4_gram12_run0Rows.map Grid.ofRows
private theorem box27973_4_gram12_run0_eq : (box27973_4_gram10_right.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b143618061613095b64386b695b495b3956195608386b1b461846180619431436095b6b695a3956195b3656083915386b1806195b6b695619586b186b995b6b6956195)) = box27973_4_gram12_run0 := by decide +kernel

private def box27973_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram12_run0.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b14361))).map Grid.toRows)
private def box27973_4_gram12_run32 : Option (Grid 12) := box27973_4_gram12_run32Rows.map Grid.ofRows
private theorem box27973_4_gram12_run32_eq : (box27973_4_gram12_run0.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b14361)) = box27973_4_gram12_run32 := by decide +kernel

private def box27973_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram12_run32.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b395))).map Grid.toRows)
private def box27973_4_gram12_run64 : Option (Grid 12) := box27973_4_gram12_run64Rows.map Grid.ofRows
private theorem box27973_4_gram12_run64_eq : (box27973_4_gram12_run32.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b395)) = box27973_4_gram12_run64 := by decide +kernel

private def box27973_4_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram12_run64.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b04360))).map Grid.toRows)
private def box27973_4_gram12_run96 : Option (Grid 12) := box27973_4_gram12_run96Rows.map Grid.ofRows
private theorem box27973_4_gram12_run96_eq : (box27973_4_gram12_run64.bind (run row27973Orientation.signs 32 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b04360)) = box27973_4_gram12_run96 := by decide +kernel

private def box27973_4_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_4_gram12_run96.bind (run row27973Orientation.signs 9 0x943194a0436060b9a0b8b0a8b09664b5b495))).map Grid.toRows)
private def box27973_4_gram12_run128 : Option (Grid 12) := box27973_4_gram12_run128Rows.map Grid.ofRows
private theorem box27973_4_gram12_run128_eq : (box27973_4_gram12_run96.bind (run row27973Orientation.signs 9 0x943194a0436060b9a0b8b0a8b09664b5b495)) = box27973_4_gram12_run128 := by decide +kernel

private theorem box27973_4_gram12_run : box27973_4_gram10_right.bind (run row27973Orientation.signs 137 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b143618061613095b64386b695b495b3956195608386b1b461846180619431436095b6b695a3956195b3656083915386b1806195b6b695619586b186b995b6b6956195) = box27973_4_gram12_run128 :=
  run_from_eq row27973Orientation.signs 32 105 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b143618061613095b64386b695b495b3956195608386b1b461846180619431436095b6b695a3956195b3656083915386b1806195b6b695619586b186b995b6b6956195 box27973_4_gram12_run0_eq (run_from_eq row27973Orientation.signs 32 73 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b14361 box27973_4_gram12_run32_eq (run_from_eq row27973Orientation.signs 32 41 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b395 box27973_4_gram12_run64_eq (run_from_eq row27973Orientation.signs 32 9 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b04360 box27973_4_gram12_run96_eq (box27973_4_gram12_run128_eq))))

def box27973_4_gram12 : Tree 12 := .close 137 0x943194a0436060b9a0b8b0a8b09664b5b495a053a0727062604276b170b1b781b46150614061645153419431903191b043606130b09664b5b495b165b0836083604286b1b461806140619431903191b043606130b396b096b165b0836083604286b1806140616130631060b942a7b396b096b6956195b165b0836083a253524386b1806161306310a3b895b6b396b695b3956195b1656083806132406130631060b995b6b096b6956195b0836083526386b14361b061806143603240613060b995b6b695b3956195b064b083608386b143618061613095b64386b695b495b3956195608386b1b461846180619431436095b6b695a3956195b3656083915386b1806195b6b695619586b186b995b6b6956195
private theorem box27973_4_gram12_checked : box27973_4_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27973_4_gram12_run (by decide +kernel)

def box27973_4_gram10 : Tree 12 := .split 1 0x98b1 5 9 (-69566030331738) box27973_4_gram11 box27973_4_gram12
private theorem box27973_4_gram10_checked : box27973_4_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_4_gram10_run box27973_4_gram10_left_eq box27973_4_gram10_right_eq box27973_4_gram11_checked box27973_4_gram12_checked

def box27973_4_gram0 : Tree 12 := .split 4 0x321043606042b781 1 9 (114756288986714) box27973_4_gram1 box27973_4_gram10
private theorem box27973_4_gram0_checked : box27973_4_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_4_start = true :=
  Tree.checkToFrom_split_eq box27973_4_gram0_run box27973_4_gram0_left_eq box27973_4_gram0_right_eq box27973_4_gram1_checked box27973_4_gram10_checked

def box27973_4 : CoherenceTree 12 := .box box27973_4_gram0

theorem box27973_4_checked : box27973_4.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27973_4_gram0)
    box27973_4_start_eq box27973_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
