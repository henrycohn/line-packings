module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8145_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box8145_15_start : Option (Grid 12) := box8145_15_startRows.map Grid.ofRows
private theorem box8145_15_start_eq : (some (angleStart row8145Pattern row8145Cuts (209329421742506, 209698857649439))) = box8145_15_start := by decide +kernel

private def box8145_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_start.bind (run row8145Orientation.signs 32 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85baba98a798b5982140431098ba97ba86ba85ba75b9b8a9b5a985a9a9b8a7b897b8ba98a798b598b8a9a9b84021214098ba85bab8a9a9b8ba98b598b89791425142))).map Grid.toRows)
private def box8145_15_gram0_run0 : Option (Grid 12) := box8145_15_gram0_run0Rows.map Grid.ofRows
private theorem box8145_15_gram0_run0_eq : (box8145_15_start.bind (run row8145Orientation.signs 32 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85baba98a798b5982140431098ba97ba86ba85ba75b9b8a9b5a985a9a9b8a7b897b8ba98a798b598b8a9a9b84021214098ba85bab8a9a9b8ba98b598b89791425142)) = box8145_15_gram0_run0 := by decide +kernel

private def box8145_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram0_run0.bind (run row8145Orientation.signs 19 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85ba))).map Grid.toRows)
private def box8145_15_gram0_run32 : Option (Grid 12) := box8145_15_gram0_run32Rows.map Grid.ofRows
private theorem box8145_15_gram0_run32_eq : (box8145_15_gram0_run0.bind (run row8145Orientation.signs 19 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85ba)) = box8145_15_gram0_run32 := by decide +kernel

private theorem box8145_15_gram0_run : box8145_15_start.bind (run row8145Orientation.signs 51 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85baba98a798b5982140431098ba97ba86ba85ba75b9b8a9b5a985a9a9b8a7b897b8ba98a798b598b8a9a9b84021214098ba85bab8a9a9b8ba98b598b89791425142) = box8145_15_gram0_run32 :=
  run_from_eq row8145Orientation.signs 32 19 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85baba98a798b5982140431098ba97ba86ba85ba75b9b8a9b5a985a9a9b8a7b897b8ba98a798b598b8a9a9b84021214098ba85bab8a9a9b8ba98b598b89791425142 box8145_15_gram0_run0_eq (box8145_15_gram0_run32_eq)

private def box8145_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram0_run32 0 0 1 5 (75234492447175) false).map Grid.toRows)
private def box8145_15_gram0_left : Option (Grid 12) := box8145_15_gram0_leftRows.map Grid.ofRows
private theorem box8145_15_gram0_left_eq : splitChild? row8145Orientation.signs box8145_15_gram0_run32 0 0 1 5 (75234492447175) false = box8145_15_gram0_left := by decide +kernel

private def box8145_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram0_run32 0 0 1 5 (75234492447175) true).map Grid.toRows)
private def box8145_15_gram0_right : Option (Grid 12) := box8145_15_gram0_rightRows.map Grid.ofRows
private theorem box8145_15_gram0_right_eq : splitChild? row8145Orientation.signs box8145_15_gram0_run32 0 0 1 5 (75234492447175) true = box8145_15_gram0_right := by decide +kernel

private def box8145_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram0_left.bind (run row8145Orientation.signs 12 0xa4b9b4a8a4b9b4a8a4b9b4a875ba65baa4b986a996b8b4a8))).map Grid.toRows)
private def box8145_15_gram1_run0 : Option (Grid 12) := box8145_15_gram1_run0Rows.map Grid.ofRows
private theorem box8145_15_gram1_run0_eq : (box8145_15_gram0_left.bind (run row8145Orientation.signs 12 0xa4b9b4a8a4b9b4a8a4b9b4a875ba65baa4b986a996b8b4a8)) = box8145_15_gram1_run0 := by decide +kernel

private theorem box8145_15_gram1_run : box8145_15_gram0_left.bind (run row8145Orientation.signs 12 0xa4b9b4a8a4b9b4a8a4b9b4a875ba65baa4b986a996b8b4a8) = box8145_15_gram1_run0 :=
  box8145_15_gram1_run0_eq

private def box8145_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram1_run0 0 0 1 5 (8002309846043) false).map Grid.toRows)
private def box8145_15_gram1_left : Option (Grid 12) := box8145_15_gram1_leftRows.map Grid.ofRows
private theorem box8145_15_gram1_left_eq : splitChild? row8145Orientation.signs box8145_15_gram1_run0 0 0 1 5 (8002309846043) false = box8145_15_gram1_left := by decide +kernel

private def box8145_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram1_run0 0 0 1 5 (8002309846043) true).map Grid.toRows)
private def box8145_15_gram1_right : Option (Grid 12) := box8145_15_gram1_rightRows.map Grid.ofRows
private theorem box8145_15_gram1_right_eq : splitChild? row8145Orientation.signs box8145_15_gram1_run0 0 0 1 5 (8002309846043) true = box8145_15_gram1_right := by decide +kernel

private def box8145_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram1_left.bind (run row8145Orientation.signs 23 0xa65265a1a25151b8a19881b5a265b194a18461849154215486515421b1a9a4b6a195b46581659142865192516541))).map Grid.toRows)
private def box8145_15_gram2_run0 : Option (Grid 12) := box8145_15_gram2_run0Rows.map Grid.ofRows
private theorem box8145_15_gram2_run0_eq : (box8145_15_gram1_left.bind (run row8145Orientation.signs 23 0xa65265a1a25151b8a19881b5a265b194a18461849154215486515421b1a9a4b6a195b46581659142865192516541)) = box8145_15_gram2_run0 := by decide +kernel

private theorem box8145_15_gram2_run : box8145_15_gram1_left.bind (run row8145Orientation.signs 23 0xa65265a1a25151b8a19881b5a265b194a18461849154215486515421b1a9a4b6a195b46581659142865192516541) = box8145_15_gram2_run0 :=
  box8145_15_gram2_run0_eq

def box8145_15_gram2 : Tree 12 := .close 23 0xa65265a1a25151b8a19881b5a265b194a18461849154215486515421b1a9a4b6a195b46581659142865192516541
private theorem box8145_15_gram2_checked : box8145_15_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box8145_15_gram2_run (by decide +kernel)

private def box8145_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram1_right.bind (run row8145Orientation.signs 18 0xa4b674b8b4a8b4a6a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8))).map Grid.toRows)
private def box8145_15_gram3_run0 : Option (Grid 12) := box8145_15_gram3_run0Rows.map Grid.ofRows
private theorem box8145_15_gram3_run0_eq : (box8145_15_gram1_right.bind (run row8145Orientation.signs 18 0xa4b674b8b4a8b4a6a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8)) = box8145_15_gram3_run0 := by decide +kernel

private theorem box8145_15_gram3_run : box8145_15_gram1_right.bind (run row8145Orientation.signs 18 0xa4b674b8b4a8b4a6a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8) = box8145_15_gram3_run0 :=
  box8145_15_gram3_run0_eq

private def box8145_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram3_run0 0 0 5 6 (92369967042589) false).map Grid.toRows)
private def box8145_15_gram3_left : Option (Grid 12) := box8145_15_gram3_leftRows.map Grid.ofRows
private theorem box8145_15_gram3_left_eq : splitChild? row8145Orientation.signs box8145_15_gram3_run0 0 0 5 6 (92369967042589) false = box8145_15_gram3_left := by decide +kernel

private def box8145_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram3_run0 0 0 5 6 (92369967042589) true).map Grid.toRows)
private def box8145_15_gram3_right : Option (Grid 12) := box8145_15_gram3_rightRows.map Grid.ofRows
private theorem box8145_15_gram3_right_eq : splitChild? row8145Orientation.signs box8145_15_gram3_run0 0 0 5 6 (92369967042589) true = box8145_15_gram3_right := by decide +kernel

private def box8145_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram3_left.bind (run row8145Orientation.signs 21 0x21303210b1942184825454822130321021303210a184218482549154548282a992a582a572a5a2658165))).map Grid.toRows)
private def box8145_15_gram4_run0 : Option (Grid 12) := box8145_15_gram4_run0Rows.map Grid.ofRows
private theorem box8145_15_gram4_run0_eq : (box8145_15_gram3_left.bind (run row8145Orientation.signs 21 0x21303210b1942184825454822130321021303210a184218482549154548282a992a582a572a5a2658165)) = box8145_15_gram4_run0 := by decide +kernel

private theorem box8145_15_gram4_run : box8145_15_gram3_left.bind (run row8145Orientation.signs 21 0x21303210b1942184825454822130321021303210a184218482549154548282a992a582a572a5a2658165) = box8145_15_gram4_run0 :=
  box8145_15_gram4_run0_eq

private def box8145_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram4_run0 0 0 4 5 (75529701155230) false).map Grid.toRows)
private def box8145_15_gram4_left : Option (Grid 12) := box8145_15_gram4_leftRows.map Grid.ofRows
private theorem box8145_15_gram4_left_eq : splitChild? row8145Orientation.signs box8145_15_gram4_run0 0 0 4 5 (75529701155230) false = box8145_15_gram4_left := by decide +kernel

private def box8145_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram4_run0 0 0 4 5 (75529701155230) true).map Grid.toRows)
private def box8145_15_gram4_right : Option (Grid 12) := box8145_15_gram4_rightRows.map Grid.ofRows
private theorem box8145_15_gram4_right_eq : splitChild? row8145Orientation.signs box8145_15_gram4_run0 0 0 4 5 (75529701155230) true = box8145_15_gram4_right := by decide +kernel

private def box8145_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram4_left.bind (run row8145Orientation.signs 23 0x5021213032102130321021303210218483b281baa1b881bab1a9a15291422130321082a9b298218492548254b154))).map Grid.toRows)
private def box8145_15_gram5_run0 : Option (Grid 12) := box8145_15_gram5_run0Rows.map Grid.ofRows
private theorem box8145_15_gram5_run0_eq : (box8145_15_gram4_left.bind (run row8145Orientation.signs 23 0x5021213032102130321021303210218483b281baa1b881bab1a9a15291422130321082a9b298218492548254b154)) = box8145_15_gram5_run0 := by decide +kernel

private theorem box8145_15_gram5_run : box8145_15_gram4_left.bind (run row8145Orientation.signs 23 0x5021213032102130321021303210218483b281baa1b881bab1a9a15291422130321082a9b298218492548254b154) = box8145_15_gram5_run0 :=
  box8145_15_gram5_run0_eq

private def box8145_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram5_run0 0 0 1 5 (41618401146609) false).map Grid.toRows)
private def box8145_15_gram5_left : Option (Grid 12) := box8145_15_gram5_leftRows.map Grid.ofRows
private theorem box8145_15_gram5_left_eq : splitChild? row8145Orientation.signs box8145_15_gram5_run0 0 0 1 5 (41618401146609) false = box8145_15_gram5_left := by decide +kernel

private def box8145_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram5_run0 0 0 1 5 (41618401146609) true).map Grid.toRows)
private def box8145_15_gram5_right : Option (Grid 12) := box8145_15_gram5_rightRows.map Grid.ofRows
private theorem box8145_15_gram5_right_eq : splitChild? row8145Orientation.signs box8145_15_gram5_run0 0 0 1 5 (41618401146609) true = box8145_15_gram5_right := by decide +kernel

private def box8145_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram5_left.bind (run row8145Orientation.signs 11 0x107371bab1a971a9a1b891a881a6b1859154a1528651))).map Grid.toRows)
private def box8145_15_gram6_run0 : Option (Grid 12) := box8145_15_gram6_run0Rows.map Grid.ofRows
private theorem box8145_15_gram6_run0_eq : (box8145_15_gram5_left.bind (run row8145Orientation.signs 11 0x107371bab1a971a9a1b891a881a6b1859154a1528651)) = box8145_15_gram6_run0 := by decide +kernel

private theorem box8145_15_gram6_run : box8145_15_gram5_left.bind (run row8145Orientation.signs 11 0x107371bab1a971a9a1b891a881a6b1859154a1528651) = box8145_15_gram6_run0 :=
  box8145_15_gram6_run0_eq

def box8145_15_gram6 : Tree 12 := .close 11 0x107371bab1a971a9a1b891a881a6b1859154a1528651
private theorem box8145_15_gram6_checked : box8145_15_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_15_gram6_run (by decide +kernel)

private def box8145_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram5_right.bind (run row8145Orientation.signs 32 0x74b174a1a471b4517451a74171baa1b8b18771a3a392a15221303210a1b893a7a3879387218482548342a35185419341431081bab1a99154a1524051532150215310))).map Grid.toRows)
private def box8145_15_gram7_run0 : Option (Grid 12) := box8145_15_gram7_run0Rows.map Grid.ofRows
private theorem box8145_15_gram7_run0_eq : (box8145_15_gram5_right.bind (run row8145Orientation.signs 32 0x74b174a1a471b4517451a74171baa1b8b18771a3a392a15221303210a1b893a7a3879387218482548342a35185419341431081bab1a99154a1524051532150215310)) = box8145_15_gram7_run0 := by decide +kernel

private def box8145_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram7_run0.bind (run row8145Orientation.signs 1 0x74b1))).map Grid.toRows)
private def box8145_15_gram7_run32 : Option (Grid 12) := box8145_15_gram7_run32Rows.map Grid.ofRows
private theorem box8145_15_gram7_run32_eq : (box8145_15_gram7_run0.bind (run row8145Orientation.signs 1 0x74b1)) = box8145_15_gram7_run32 := by decide +kernel

private theorem box8145_15_gram7_run : box8145_15_gram5_right.bind (run row8145Orientation.signs 33 0x74b174a1a471b4517451a74171baa1b8b18771a3a392a15221303210a1b893a7a3879387218482548342a35185419341431081bab1a99154a1524051532150215310) = box8145_15_gram7_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x74b174a1a471b4517451a74171baa1b8b18771a3a392a15221303210a1b893a7a3879387218482548342a35185419341431081bab1a99154a1524051532150215310 box8145_15_gram7_run0_eq (box8145_15_gram7_run32_eq)

def box8145_15_gram7 : Tree 12 := .close 33 0x74b174a1a471b4517451a74171baa1b8b18771a3a392a15221303210a1b893a7a3879387218482548342a35185419341431081bab1a99154a1524051532150215310
private theorem box8145_15_gram7_checked : box8145_15_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram7_run (by decide +kernel)

def box8145_15_gram5 : Tree 12 := .split 23 0x5021213032102130321021303210218483b281baa1b881bab1a9a15291422130321082a9b298218492548254b154 1 5 (41618401146609) box8145_15_gram6 box8145_15_gram7
private theorem box8145_15_gram5_checked : box8145_15_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram5_run box8145_15_gram5_left_eq box8145_15_gram5_right_eq box8145_15_gram6_checked box8145_15_gram7_checked

private def box8145_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram4_right.bind (run row8145Orientation.signs 13 0x7032723170312130321072a971a972982184925482549154a152))).map Grid.toRows)
private def box8145_15_gram8_run0 : Option (Grid 12) := box8145_15_gram8_run0Rows.map Grid.ofRows
private theorem box8145_15_gram8_run0_eq : (box8145_15_gram4_right.bind (run row8145Orientation.signs 13 0x7032723170312130321072a971a972982184925482549154a152)) = box8145_15_gram8_run0 := by decide +kernel

private theorem box8145_15_gram8_run : box8145_15_gram4_right.bind (run row8145Orientation.signs 13 0x7032723170312130321072a971a972982184925482549154a152) = box8145_15_gram8_run0 :=
  box8145_15_gram8_run0_eq

def box8145_15_gram8 : Tree 12 := .close 13 0x7032723170312130321072a971a972982184925482549154a152
private theorem box8145_15_gram8_checked : box8145_15_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram8_run (by decide +kernel)

def box8145_15_gram4 : Tree 12 := .split 21 0x21303210b1942184825454822130321021303210a184218482549154548282a992a582a572a5a2658165 4 5 (75529701155230) box8145_15_gram5 box8145_15_gram8
private theorem box8145_15_gram4_checked : box8145_15_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram4_run box8145_15_gram4_left_eq box8145_15_gram4_right_eq box8145_15_gram5_checked box8145_15_gram8_checked

private def box8145_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram3_right.bind (run row8145Orientation.signs 30 0x704343828342703282417231432140212130321082a642a621a572a4a1848654a254715486b9a4b874b854b681b596a572a5b465a265b165b1947564))).map Grid.toRows)
private def box8145_15_gram9_run0 : Option (Grid 12) := box8145_15_gram9_run0Rows.map Grid.ofRows
private theorem box8145_15_gram9_run0_eq : (box8145_15_gram3_right.bind (run row8145Orientation.signs 30 0x704343828342703282417231432140212130321082a642a621a572a4a1848654a254715486b9a4b874b854b681b596a572a5b465a265b165b1947564)) = box8145_15_gram9_run0 := by decide +kernel

private theorem box8145_15_gram9_run : box8145_15_gram3_right.bind (run row8145Orientation.signs 30 0x704343828342703282417231432140212130321082a642a621a572a4a1848654a254715486b9a4b874b854b681b596a572a5b465a265b165b1947564) = box8145_15_gram9_run0 :=
  box8145_15_gram9_run0_eq

def box8145_15_gram9 : Tree 12 := .close 30 0x704343828342703282417231432140212130321082a642a621a572a4a1848654a254715486b9a4b874b854b681b596a572a5b465a265b165b1947564
private theorem box8145_15_gram9_checked : box8145_15_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram9_run (by decide +kernel)

def box8145_15_gram3 : Tree 12 := .split 18 0xa4b674b8b4a8b4a6a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8 5 6 (92369967042589) box8145_15_gram4 box8145_15_gram9
private theorem box8145_15_gram3_checked : box8145_15_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_15_gram3_run box8145_15_gram3_left_eq box8145_15_gram3_right_eq box8145_15_gram4_checked box8145_15_gram9_checked

def box8145_15_gram1 : Tree 12 := .split 12 0xa4b9b4a8a4b9b4a8a4b9b4a875ba65baa4b986a996b8b4a8 1 5 (8002309846043) box8145_15_gram2 box8145_15_gram3
private theorem box8145_15_gram1_checked : box8145_15_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram1_run box8145_15_gram1_left_eq box8145_15_gram1_right_eq box8145_15_gram2_checked box8145_15_gram3_checked

private def box8145_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram0_right.bind (run row8145Orientation.signs 29 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8759897ba65baa4b9b4a8a798b598))).map Grid.toRows)
private def box8145_15_gram10_run0 : Option (Grid 12) := box8145_15_gram10_run0Rows.map Grid.ofRows
private theorem box8145_15_gram10_run0_eq : (box8145_15_gram0_right.bind (run row8145Orientation.signs 29 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8759897ba65baa4b9b4a8a798b598)) = box8145_15_gram10_run0 := by decide +kernel

private theorem box8145_15_gram10_run : box8145_15_gram0_right.bind (run row8145Orientation.signs 29 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8759897ba65baa4b9b4a8a798b598) = box8145_15_gram10_run0 :=
  box8145_15_gram10_run0_eq

private def box8145_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram10_run0 0 0 1 5 (142466675048307) false).map Grid.toRows)
private def box8145_15_gram10_left : Option (Grid 12) := box8145_15_gram10_leftRows.map Grid.ofRows
private theorem box8145_15_gram10_left_eq : splitChild? row8145Orientation.signs box8145_15_gram10_run0 0 0 1 5 (142466675048307) false = box8145_15_gram10_left := by decide +kernel

private def box8145_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram10_run0 0 0 1 5 (142466675048307) true).map Grid.toRows)
private def box8145_15_gram10_right : Option (Grid 12) := box8145_15_gram10_rightRows.map Grid.ofRows
private theorem box8145_15_gram10_right_eq : splitChild? row8145Orientation.signs box8145_15_gram10_run0 0 0 1 5 (142466675048307) true = box8145_15_gram10_right := by decide +kernel

private def box8145_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram10_left.bind (run row8145Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box8145_15_gram11_run0 : Option (Grid 12) := box8145_15_gram11_run0Rows.map Grid.ofRows
private theorem box8145_15_gram11_run0_eq : (box8145_15_gram10_left.bind (run row8145Orientation.signs 1 0xb4a6)) = box8145_15_gram11_run0 := by decide +kernel

private theorem box8145_15_gram11_run : box8145_15_gram10_left.bind (run row8145Orientation.signs 1 0xb4a6) = box8145_15_gram11_run0 :=
  box8145_15_gram11_run0_eq

private def box8145_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram11_run0 0 0 5 6 (92369967042589) false).map Grid.toRows)
private def box8145_15_gram11_left : Option (Grid 12) := box8145_15_gram11_leftRows.map Grid.ofRows
private theorem box8145_15_gram11_left_eq : splitChild? row8145Orientation.signs box8145_15_gram11_run0 0 0 5 6 (92369967042589) false = box8145_15_gram11_left := by decide +kernel

private def box8145_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram11_run0 0 0 5 6 (92369967042589) true).map Grid.toRows)
private def box8145_15_gram11_right : Option (Grid 12) := box8145_15_gram11_rightRows.map Grid.ofRows
private theorem box8145_15_gram11_right_eq : splitChild? row8145Orientation.signs box8145_15_gram11_run0 0 0 5 6 (92369967042589) true = box8145_15_gram11_right := by decide +kernel

private def box8145_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram11_left.bind (run row8145Orientation.signs 7 0x5482a15282a992a582a572a5a265))).map Grid.toRows)
private def box8145_15_gram12_run0 : Option (Grid 12) := box8145_15_gram12_run0Rows.map Grid.ofRows
private theorem box8145_15_gram12_run0_eq : (box8145_15_gram11_left.bind (run row8145Orientation.signs 7 0x5482a15282a992a582a572a5a265)) = box8145_15_gram12_run0 := by decide +kernel

private theorem box8145_15_gram12_run : box8145_15_gram11_left.bind (run row8145Orientation.signs 7 0x5482a15282a992a582a572a5a265) = box8145_15_gram12_run0 :=
  box8145_15_gram12_run0_eq

private def box8145_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram12_run0 0 0 4 5 (75529701155230) false).map Grid.toRows)
private def box8145_15_gram12_left : Option (Grid 12) := box8145_15_gram12_leftRows.map Grid.ofRows
private theorem box8145_15_gram12_left_eq : splitChild? row8145Orientation.signs box8145_15_gram12_run0 0 0 4 5 (75529701155230) false = box8145_15_gram12_left := by decide +kernel

private def box8145_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram12_run0 0 0 4 5 (75529701155230) true).map Grid.toRows)
private def box8145_15_gram12_right : Option (Grid 12) := box8145_15_gram12_rightRows.map Grid.ofRows
private theorem box8145_15_gram12_right_eq : splitChild? row8145Orientation.signs box8145_15_gram12_run0 0 0 4 5 (75529701155230) true = box8145_15_gram12_right := by decide +kernel

private def box8145_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram12_left.bind (run row8145Orientation.signs 2 0xb1948254))).map Grid.toRows)
private def box8145_15_gram13_run0 : Option (Grid 12) := box8145_15_gram13_run0Rows.map Grid.ofRows
private theorem box8145_15_gram13_run0_eq : (box8145_15_gram12_left.bind (run row8145Orientation.signs 2 0xb1948254)) = box8145_15_gram13_run0 := by decide +kernel

private theorem box8145_15_gram13_run : box8145_15_gram12_left.bind (run row8145Orientation.signs 2 0xb1948254) = box8145_15_gram13_run0 :=
  box8145_15_gram13_run0_eq

private def box8145_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram13_run0 0 0 1 5 (108850583747741) false).map Grid.toRows)
private def box8145_15_gram13_left : Option (Grid 12) := box8145_15_gram13_leftRows.map Grid.ofRows
private theorem box8145_15_gram13_left_eq : splitChild? row8145Orientation.signs box8145_15_gram13_run0 0 0 1 5 (108850583747741) false = box8145_15_gram13_left := by decide +kernel

private def box8145_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram13_run0 0 0 1 5 (108850583747741) true).map Grid.toRows)
private def box8145_15_gram13_right : Option (Grid 12) := box8145_15_gram13_rightRows.map Grid.ofRows
private theorem box8145_15_gram13_right_eq : splitChild? row8145Orientation.signs box8145_15_gram13_run0 0 0 1 5 (108850583747741) true = box8145_15_gram13_right := by decide +kernel

private theorem box8145_15_gram14_run : box8145_15_gram13_left.bind (run row8145Orientation.signs 0 0x0) = box8145_15_gram13_left :=
  run_from_zero row8145Orientation.signs 0 box8145_15_gram13_left

private def box8145_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram13_left 0 0 5 6 (61123169498095) false).map Grid.toRows)
private def box8145_15_gram14_left : Option (Grid 12) := box8145_15_gram14_leftRows.map Grid.ofRows
private theorem box8145_15_gram14_left_eq : splitChild? row8145Orientation.signs box8145_15_gram13_left 0 0 5 6 (61123169498095) false = box8145_15_gram14_left := by decide +kernel

private def box8145_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram13_left 0 0 5 6 (61123169498095) true).map Grid.toRows)
private def box8145_15_gram14_right : Option (Grid 12) := box8145_15_gram14_rightRows.map Grid.ofRows
private theorem box8145_15_gram14_right_eq : splitChild? row8145Orientation.signs box8145_15_gram13_left 0 0 5 6 (61123169498095) true = box8145_15_gram14_right := by decide +kernel

private def box8145_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram14_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_15_gram15_run0 : Option (Grid 12) := box8145_15_gram15_run0Rows.map Grid.ofRows
private theorem box8145_15_gram15_run0_eq : (box8145_15_gram14_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_15_gram15_run0 := by decide +kernel

private theorem box8145_15_gram15_run : box8145_15_gram14_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_15_gram15_run0 :=
  box8145_15_gram15_run0_eq

def box8145_15_gram15 : Tree 12 := .close 1 0xa652
private theorem box8145_15_gram15_checked : box8145_15_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box8145_15_gram15_run (by decide +kernel)

private def box8145_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram14_right.bind (run row8145Orientation.signs 32 0x2073724370434382834240518241432121303210218482412130321021842130321081ba42a621a6a184b15482a972a9a4b874b892a5b465a265b165a1658165a152))).map Grid.toRows)
private def box8145_15_gram16_run0 : Option (Grid 12) := box8145_15_gram16_run0Rows.map Grid.ofRows
private theorem box8145_15_gram16_run0_eq : (box8145_15_gram14_right.bind (run row8145Orientation.signs 32 0x2073724370434382834240518241432121303210218482412130321021842130321081ba42a621a6a184b15482a972a9a4b874b892a5b465a265b165a1658165a152)) = box8145_15_gram16_run0 := by decide +kernel

private def box8145_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram16_run0.bind (run row8145Orientation.signs 1 0x2073))).map Grid.toRows)
private def box8145_15_gram16_run32 : Option (Grid 12) := box8145_15_gram16_run32Rows.map Grid.ofRows
private theorem box8145_15_gram16_run32_eq : (box8145_15_gram16_run0.bind (run row8145Orientation.signs 1 0x2073)) = box8145_15_gram16_run32 := by decide +kernel

private theorem box8145_15_gram16_run : box8145_15_gram14_right.bind (run row8145Orientation.signs 33 0x2073724370434382834240518241432121303210218482412130321021842130321081ba42a621a6a184b15482a972a9a4b874b892a5b465a265b165a1658165a152) = box8145_15_gram16_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x2073724370434382834240518241432121303210218482412130321021842130321081ba42a621a6a184b15482a972a9a4b874b892a5b465a265b165a1658165a152 box8145_15_gram16_run0_eq (box8145_15_gram16_run32_eq)

def box8145_15_gram16 : Tree 12 := .close 33 0x2073724370434382834240518241432121303210218482412130321021842130321081ba42a621a6a184b15482a972a9a4b874b892a5b465a265b165a1658165a152
private theorem box8145_15_gram16_checked : box8145_15_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram16_run (by decide +kernel)

def box8145_15_gram14 : Tree 12 := .split 0 0x0 5 6 (61123169498095) box8145_15_gram15 box8145_15_gram16
private theorem box8145_15_gram14_checked : box8145_15_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram14_run box8145_15_gram14_left_eq box8145_15_gram14_right_eq box8145_15_gram15_checked box8145_15_gram16_checked

private def box8145_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram13_right.bind (run row8145Orientation.signs 12 0x504240515041504240515042405150424051504240515041))).map Grid.toRows)
private def box8145_15_gram17_run0 : Option (Grid 12) := box8145_15_gram17_run0Rows.map Grid.ofRows
private theorem box8145_15_gram17_run0_eq : (box8145_15_gram13_right.bind (run row8145Orientation.signs 12 0x504240515041504240515042405150424051504240515041)) = box8145_15_gram17_run0 := by decide +kernel

private theorem box8145_15_gram17_run : box8145_15_gram13_right.bind (run row8145Orientation.signs 12 0x504240515041504240515042405150424051504240515041) = box8145_15_gram17_run0 :=
  box8145_15_gram17_run0_eq

private def box8145_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram17_run0 0 0 5 6 (61123169498095) false).map Grid.toRows)
private def box8145_15_gram17_left : Option (Grid 12) := box8145_15_gram17_leftRows.map Grid.ofRows
private theorem box8145_15_gram17_left_eq : splitChild? row8145Orientation.signs box8145_15_gram17_run0 0 0 5 6 (61123169498095) false = box8145_15_gram17_left := by decide +kernel

private def box8145_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram17_run0 0 0 5 6 (61123169498095) true).map Grid.toRows)
private def box8145_15_gram17_right : Option (Grid 12) := box8145_15_gram17_rightRows.map Grid.ofRows
private theorem box8145_15_gram17_right_eq : splitChild? row8145Orientation.signs box8145_15_gram17_run0 0 0 5 6 (61123169498095) true = box8145_15_gram17_right := by decide +kernel

private def box8145_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram17_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_15_gram18_run0 : Option (Grid 12) := box8145_15_gram18_run0Rows.map Grid.ofRows
private theorem box8145_15_gram18_run0_eq : (box8145_15_gram17_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_15_gram18_run0 := by decide +kernel

private theorem box8145_15_gram18_run : box8145_15_gram17_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_15_gram18_run0 :=
  box8145_15_gram18_run0_eq

def box8145_15_gram18 : Tree 12 := .close 1 0xa652
private theorem box8145_15_gram18_checked : box8145_15_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box8145_15_gram18_run (by decide +kernel)

private def box8145_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram17_right.bind (run row8145Orientation.signs 32 0xa09890a78065a07480737043504290516051405170417130431070a4a05250424051504180317031713081ba42a670a4b154a152a0526052834250424051213043103210a4b874b8b465a265b165a165216550424051))).map Grid.toRows)
private def box8145_15_gram19_run0 : Option (Grid 12) := box8145_15_gram19_run0Rows.map Grid.ofRows
private theorem box8145_15_gram19_run0_eq : (box8145_15_gram17_right.bind (run row8145Orientation.signs 32 0xa09890a78065a07480737043504290516051405170417130431070a4a05250424051504180317031713081ba42a670a4b154a152a0526052834250424051213043103210a4b874b8b465a265b165a165216550424051)) = box8145_15_gram19_run0 := by decide +kernel

private def box8145_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram19_run0.bind (run row8145Orientation.signs 11 0xa09890a78065a0748073704350429051605140517041))).map Grid.toRows)
private def box8145_15_gram19_run32 : Option (Grid 12) := box8145_15_gram19_run32Rows.map Grid.ofRows
private theorem box8145_15_gram19_run32_eq : (box8145_15_gram19_run0.bind (run row8145Orientation.signs 11 0xa09890a78065a0748073704350429051605140517041)) = box8145_15_gram19_run32 := by decide +kernel

private theorem box8145_15_gram19_run : box8145_15_gram17_right.bind (run row8145Orientation.signs 43 0xa09890a78065a07480737043504290516051405170417130431070a4a05250424051504180317031713081ba42a670a4b154a152a0526052834250424051213043103210a4b874b8b465a265b165a165216550424051) = box8145_15_gram19_run32 :=
  run_from_eq row8145Orientation.signs 32 11 0xa09890a78065a07480737043504290516051405170417130431070a4a05250424051504180317031713081ba42a670a4b154a152a0526052834250424051213043103210a4b874b8b465a265b165a165216550424051 box8145_15_gram19_run0_eq (box8145_15_gram19_run32_eq)

def box8145_15_gram19 : Tree 12 := .close 43 0xa09890a78065a07480737043504290516051405170417130431070a4a05250424051504180317031713081ba42a670a4b154a152a0526052834250424051213043103210a4b874b8b465a265b165a165216550424051
private theorem box8145_15_gram19_checked : box8145_15_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram19_run (by decide +kernel)

def box8145_15_gram17 : Tree 12 := .split 12 0x504240515041504240515042405150424051504240515041 5 6 (61123169498095) box8145_15_gram18 box8145_15_gram19
private theorem box8145_15_gram17_checked : box8145_15_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box8145_15_gram17_run box8145_15_gram17_left_eq box8145_15_gram17_right_eq box8145_15_gram18_checked box8145_15_gram19_checked

def box8145_15_gram13 : Tree 12 := .split 2 0xb1948254 1 5 (108850583747741) box8145_15_gram14 box8145_15_gram17
private theorem box8145_15_gram13_checked : box8145_15_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram13_run box8145_15_gram13_left_eq box8145_15_gram13_right_eq box8145_15_gram14_checked box8145_15_gram17_checked

private def box8145_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram12_right.bind (run row8145Orientation.signs 18 0x2173321072a971a9a184218492549154a1928192548282a9a4b872989285825491548542))).map Grid.toRows)
private def box8145_15_gram20_run0 : Option (Grid 12) := box8145_15_gram20_run0Rows.map Grid.ofRows
private theorem box8145_15_gram20_run0_eq : (box8145_15_gram12_right.bind (run row8145Orientation.signs 18 0x2173321072a971a9a184218492549154a1928192548282a9a4b872989285825491548542)) = box8145_15_gram20_run0 := by decide +kernel

private theorem box8145_15_gram20_run : box8145_15_gram12_right.bind (run row8145Orientation.signs 18 0x2173321072a971a9a184218492549154a1928192548282a9a4b872989285825491548542) = box8145_15_gram20_run0 :=
  box8145_15_gram20_run0_eq

def box8145_15_gram20 : Tree 12 := .close 18 0x2173321072a971a9a184218492549154a1928192548282a9a4b872989285825491548542
private theorem box8145_15_gram20_checked : box8145_15_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram20_run (by decide +kernel)

def box8145_15_gram12 : Tree 12 := .split 7 0x5482a15282a992a582a572a5a265 4 5 (75529701155230) box8145_15_gram13 box8145_15_gram20
private theorem box8145_15_gram12_checked : box8145_15_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram12_run box8145_15_gram12_left_eq box8145_15_gram12_right_eq box8145_15_gram13_checked box8145_15_gram20_checked

private def box8145_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram11_right.bind (run row8145Orientation.signs 29 0x20737243704343828342824143212130321082a62184865442a682a581b472a4b194a2548254915486b9a4b874b854b696a572a5b465a2657564))).map Grid.toRows)
private def box8145_15_gram21_run0 : Option (Grid 12) := box8145_15_gram21_run0Rows.map Grid.ofRows
private theorem box8145_15_gram21_run0_eq : (box8145_15_gram11_right.bind (run row8145Orientation.signs 29 0x20737243704343828342824143212130321082a62184865442a682a581b472a4b194a2548254915486b9a4b874b854b696a572a5b465a2657564)) = box8145_15_gram21_run0 := by decide +kernel

private theorem box8145_15_gram21_run : box8145_15_gram11_right.bind (run row8145Orientation.signs 29 0x20737243704343828342824143212130321082a62184865442a682a581b472a4b194a2548254915486b9a4b874b854b696a572a5b465a2657564) = box8145_15_gram21_run0 :=
  box8145_15_gram21_run0_eq

def box8145_15_gram21 : Tree 12 := .close 29 0x20737243704343828342824143212130321082a62184865442a682a581b472a4b194a2548254915486b9a4b874b854b696a572a5b465a2657564
private theorem box8145_15_gram21_checked : box8145_15_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram21_run (by decide +kernel)

def box8145_15_gram11 : Tree 12 := .split 1 0xb4a6 5 6 (92369967042589) box8145_15_gram12 box8145_15_gram21
private theorem box8145_15_gram11_checked : box8145_15_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram11_run box8145_15_gram11_left_eq box8145_15_gram11_right_eq box8145_15_gram12_checked box8145_15_gram21_checked

private def box8145_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram10_right.bind (run row8145Orientation.signs 16 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8))).map Grid.toRows)
private def box8145_15_gram22_run0 : Option (Grid 12) := box8145_15_gram22_run0Rows.map Grid.ofRows
private theorem box8145_15_gram22_run0_eq : (box8145_15_gram10_right.bind (run row8145Orientation.signs 16 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8)) = box8145_15_gram22_run0 := by decide +kernel

private theorem box8145_15_gram22_run : box8145_15_gram10_right.bind (run row8145Orientation.signs 16 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8) = box8145_15_gram22_run0 :=
  box8145_15_gram22_run0_eq

private def box8145_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram22_run0 0 0 5 6 (92369967042589) false).map Grid.toRows)
private def box8145_15_gram22_left : Option (Grid 12) := box8145_15_gram22_leftRows.map Grid.ofRows
private theorem box8145_15_gram22_left_eq : splitChild? row8145Orientation.signs box8145_15_gram22_run0 0 0 5 6 (92369967042589) false = box8145_15_gram22_left := by decide +kernel

private def box8145_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram22_run0 0 0 5 6 (92369967042589) true).map Grid.toRows)
private def box8145_15_gram22_right : Option (Grid 12) := box8145_15_gram22_rightRows.map Grid.ofRows
private theorem box8145_15_gram22_right_eq : splitChild? row8145Orientation.signs box8145_15_gram22_run0 0 0 5 6 (92369967042589) true = box8145_15_gram22_right := by decide +kernel

private def box8145_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram22_left.bind (run row8145Orientation.signs 5 0x82a992a582a572a5a265))).map Grid.toRows)
private def box8145_15_gram23_run0 : Option (Grid 12) := box8145_15_gram23_run0Rows.map Grid.ofRows
private theorem box8145_15_gram23_run0_eq : (box8145_15_gram22_left.bind (run row8145Orientation.signs 5 0x82a992a582a572a5a265)) = box8145_15_gram23_run0 := by decide +kernel

private theorem box8145_15_gram23_run : box8145_15_gram22_left.bind (run row8145Orientation.signs 5 0x82a992a582a572a5a265) = box8145_15_gram23_run0 :=
  box8145_15_gram23_run0_eq

private def box8145_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram23_run0 0 0 4 5 (75529701155230) false).map Grid.toRows)
private def box8145_15_gram23_left : Option (Grid 12) := box8145_15_gram23_leftRows.map Grid.ofRows
private theorem box8145_15_gram23_left_eq : splitChild? row8145Orientation.signs box8145_15_gram23_run0 0 0 4 5 (75529701155230) false = box8145_15_gram23_left := by decide +kernel

private def box8145_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram23_run0 0 0 4 5 (75529701155230) true).map Grid.toRows)
private def box8145_15_gram23_right : Option (Grid 12) := box8145_15_gram23_rightRows.map Grid.ofRows
private theorem box8145_15_gram23_right_eq : splitChild? row8145Orientation.signs box8145_15_gram23_run0 0 0 4 5 (75529701155230) true = box8145_15_gram23_right := by decide +kernel

private def box8145_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram23_left.bind (run row8145Orientation.signs 3 0xb29882545041))).map Grid.toRows)
private def box8145_15_gram24_run0 : Option (Grid 12) := box8145_15_gram24_run0Rows.map Grid.ofRows
private theorem box8145_15_gram24_run0_eq : (box8145_15_gram23_left.bind (run row8145Orientation.signs 3 0xb29882545041)) = box8145_15_gram24_run0 := by decide +kernel

private theorem box8145_15_gram24_run : box8145_15_gram23_left.bind (run row8145Orientation.signs 3 0xb29882545041) = box8145_15_gram24_run0 :=
  box8145_15_gram24_run0_eq

private def box8145_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram24_run0 0 0 1 5 (176082766348873) false).map Grid.toRows)
private def box8145_15_gram24_left : Option (Grid 12) := box8145_15_gram24_leftRows.map Grid.ofRows
private theorem box8145_15_gram24_left_eq : splitChild? row8145Orientation.signs box8145_15_gram24_run0 0 0 1 5 (176082766348873) false = box8145_15_gram24_left := by decide +kernel

private def box8145_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram24_run0 0 0 1 5 (176082766348873) true).map Grid.toRows)
private def box8145_15_gram24_right : Option (Grid 12) := box8145_15_gram24_rightRows.map Grid.ofRows
private theorem box8145_15_gram24_right_eq : splitChild? row8145Orientation.signs box8145_15_gram24_run0 0 0 1 5 (176082766348873) true = box8145_15_gram24_right := by decide +kernel

private def box8145_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram24_left.bind (run row8145Orientation.signs 24 0x213032104051504121304310321040515041213032104051504121304051504132104051504121303210215440515310))).map Grid.toRows)
private def box8145_15_gram25_run0 : Option (Grid 12) := box8145_15_gram25_run0Rows.map Grid.ofRows
private theorem box8145_15_gram25_run0_eq : (box8145_15_gram24_left.bind (run row8145Orientation.signs 24 0x213032104051504121304310321040515041213032104051504121304051504132104051504121303210215440515310)) = box8145_15_gram25_run0 := by decide +kernel

private theorem box8145_15_gram25_run : box8145_15_gram24_left.bind (run row8145Orientation.signs 24 0x213032104051504121304310321040515041213032104051504121304051504132104051504121303210215440515310) = box8145_15_gram25_run0 :=
  box8145_15_gram25_run0_eq

private def box8145_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram25_run0 0 0 5 6 (61123169498095) false).map Grid.toRows)
private def box8145_15_gram25_left : Option (Grid 12) := box8145_15_gram25_leftRows.map Grid.ofRows
private theorem box8145_15_gram25_left_eq : splitChild? row8145Orientation.signs box8145_15_gram25_run0 0 0 5 6 (61123169498095) false = box8145_15_gram25_left := by decide +kernel

private def box8145_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_15_gram25_run0 0 0 5 6 (61123169498095) true).map Grid.toRows)
private def box8145_15_gram25_right : Option (Grid 12) := box8145_15_gram25_rightRows.map Grid.ofRows
private theorem box8145_15_gram25_right_eq : splitChild? row8145Orientation.signs box8145_15_gram25_run0 0 0 5 6 (61123169498095) true = box8145_15_gram25_right := by decide +kernel

private def box8145_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram25_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_15_gram26_run0 : Option (Grid 12) := box8145_15_gram26_run0Rows.map Grid.ofRows
private theorem box8145_15_gram26_run0_eq : (box8145_15_gram25_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_15_gram26_run0 := by decide +kernel

private theorem box8145_15_gram26_run : box8145_15_gram25_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_15_gram26_run0 :=
  box8145_15_gram26_run0_eq

def box8145_15_gram26 : Tree 12 := .close 1 0xa652
private theorem box8145_15_gram26_checked : box8145_15_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_15_gram26_run (by decide +kernel)

private def box8145_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram25_right.bind (run row8145Orientation.signs 30 0xb3a9b3a893a893a79387a35253425341a320431032104051504121303210a387a052834250424051213032102154504242a683b282a9a4b8b465a265))).map Grid.toRows)
private def box8145_15_gram27_run0 : Option (Grid 12) := box8145_15_gram27_run0Rows.map Grid.ofRows
private theorem box8145_15_gram27_run0_eq : (box8145_15_gram25_right.bind (run row8145Orientation.signs 30 0xb3a9b3a893a893a79387a35253425341a320431032104051504121303210a387a052834250424051213032102154504242a683b282a9a4b8b465a265)) = box8145_15_gram27_run0 := by decide +kernel

private theorem box8145_15_gram27_run : box8145_15_gram25_right.bind (run row8145Orientation.signs 30 0xb3a9b3a893a893a79387a35253425341a320431032104051504121303210a387a052834250424051213032102154504242a683b282a9a4b8b465a265) = box8145_15_gram27_run0 :=
  box8145_15_gram27_run0_eq

def box8145_15_gram27 : Tree 12 := .close 30 0xb3a9b3a893a893a79387a35253425341a320431032104051504121303210a387a052834250424051213032102154504242a683b282a9a4b8b465a265
private theorem box8145_15_gram27_checked : box8145_15_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram27_run (by decide +kernel)

def box8145_15_gram25 : Tree 12 := .split 24 0x213032104051504121304310321040515041213032104051504121304051504132104051504121303210215440515310 5 6 (61123169498095) box8145_15_gram26 box8145_15_gram27
private theorem box8145_15_gram25_checked : box8145_15_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram25_run box8145_15_gram25_left_eq box8145_15_gram25_right_eq box8145_15_gram26_checked box8145_15_gram27_checked

private def box8145_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram24_right.bind (run row8145Orientation.signs 7 0x4210215440525041541040525041))).map Grid.toRows)
private def box8145_15_gram28_run0 : Option (Grid 12) := box8145_15_gram28_run0Rows.map Grid.ofRows
private theorem box8145_15_gram28_run0_eq : (box8145_15_gram24_right.bind (run row8145Orientation.signs 7 0x4210215440525041541040525041)) = box8145_15_gram28_run0 := by decide +kernel

private theorem box8145_15_gram28_run : box8145_15_gram24_right.bind (run row8145Orientation.signs 7 0x4210215440525041541040525041) = box8145_15_gram28_run0 :=
  box8145_15_gram28_run0_eq

def box8145_15_gram28 : Tree 12 := .close 7 0x4210215440525041541040525041
private theorem box8145_15_gram28_checked : box8145_15_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram28_run (by decide +kernel)

def box8145_15_gram24 : Tree 12 := .split 3 0xb29882545041 1 5 (176082766348873) box8145_15_gram25 box8145_15_gram28
private theorem box8145_15_gram24_checked : box8145_15_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram24_run box8145_15_gram24_left_eq box8145_15_gram24_right_eq box8145_15_gram25_checked box8145_15_gram28_checked

private def box8145_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram23_right.bind (run row8145Orientation.signs 32 0x312032b721848192b38283528542534121305320321072a982a5b285a285928521848192854242a682a5925491545482854282a9a4b8b29872989285b46582548542))).map Grid.toRows)
private def box8145_15_gram29_run0 : Option (Grid 12) := box8145_15_gram29_run0Rows.map Grid.ofRows
private theorem box8145_15_gram29_run0_eq : (box8145_15_gram23_right.bind (run row8145Orientation.signs 32 0x312032b721848192b38283528542534121305320321072a982a5b285a285928521848192854242a682a5925491545482854282a9a4b8b29872989285b46582548542)) = box8145_15_gram29_run0 := by decide +kernel

private def box8145_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram29_run0.bind (run row8145Orientation.signs 1 0x3120))).map Grid.toRows)
private def box8145_15_gram29_run32 : Option (Grid 12) := box8145_15_gram29_run32Rows.map Grid.ofRows
private theorem box8145_15_gram29_run32_eq : (box8145_15_gram29_run0.bind (run row8145Orientation.signs 1 0x3120)) = box8145_15_gram29_run32 := by decide +kernel

private theorem box8145_15_gram29_run : box8145_15_gram23_right.bind (run row8145Orientation.signs 33 0x312032b721848192b38283528542534121305320321072a982a5b285a285928521848192854242a682a5925491545482854282a9a4b8b29872989285b46582548542) = box8145_15_gram29_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x312032b721848192b38283528542534121305320321072a982a5b285a285928521848192854242a682a5925491545482854282a9a4b8b29872989285b46582548542 box8145_15_gram29_run0_eq (box8145_15_gram29_run32_eq)

def box8145_15_gram29 : Tree 12 := .close 33 0x312032b721848192b38283528542534121305320321072a982a5b285a285928521848192854242a682a5925491545482854282a9a4b8b29872989285b46582548542
private theorem box8145_15_gram29_checked : box8145_15_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram29_run (by decide +kernel)

def box8145_15_gram23 : Tree 12 := .split 5 0x82a992a582a572a5a265 4 5 (75529701155230) box8145_15_gram24 box8145_15_gram29
private theorem box8145_15_gram23_checked : box8145_15_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box8145_15_gram23_run box8145_15_gram23_left_eq box8145_15_gram23_right_eq box8145_15_gram24_checked box8145_15_gram29_checked

private def box8145_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_15_gram22_right.bind (run row8145Orientation.signs 29 0x7253754372434382835243525342534182414321213053203210218442a682a581b472a4b194a25482549154a4b874b654b672a5b465a2657564))).map Grid.toRows)
private def box8145_15_gram30_run0 : Option (Grid 12) := box8145_15_gram30_run0Rows.map Grid.ofRows
private theorem box8145_15_gram30_run0_eq : (box8145_15_gram22_right.bind (run row8145Orientation.signs 29 0x7253754372434382835243525342534182414321213053203210218442a682a581b472a4b194a25482549154a4b874b654b672a5b465a2657564)) = box8145_15_gram30_run0 := by decide +kernel

private theorem box8145_15_gram30_run : box8145_15_gram22_right.bind (run row8145Orientation.signs 29 0x7253754372434382835243525342534182414321213053203210218442a682a581b472a4b194a25482549154a4b874b654b672a5b465a2657564) = box8145_15_gram30_run0 :=
  box8145_15_gram30_run0_eq

def box8145_15_gram30 : Tree 12 := .close 29 0x7253754372434382835243525342534182414321213053203210218442a682a581b472a4b194a25482549154a4b874b654b672a5b465a2657564
private theorem box8145_15_gram30_checked : box8145_15_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_15_gram30_run (by decide +kernel)

def box8145_15_gram22 : Tree 12 := .split 16 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8 5 6 (92369967042589) box8145_15_gram23 box8145_15_gram30
private theorem box8145_15_gram22_checked : box8145_15_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box8145_15_gram22_run box8145_15_gram22_left_eq box8145_15_gram22_right_eq box8145_15_gram23_checked box8145_15_gram30_checked

def box8145_15_gram10 : Tree 12 := .split 29 0xa4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8a4b9b4a8759897ba65baa4b9b4a8a798b598 1 5 (142466675048307) box8145_15_gram11 box8145_15_gram22
private theorem box8145_15_gram10_checked : box8145_15_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_15_gram10_run box8145_15_gram10_left_eq box8145_15_gram10_right_eq box8145_15_gram11_checked box8145_15_gram22_checked

def box8145_15_gram0 : Tree 12 := .split 51 0x97ba85baa4b986a9b4a8a798b59897ba85baa4b9b4a8a798b59897ba85baa798b59897ba85baba98a798b5982140431098ba97ba86ba85ba75b9b8a9b5a985a9a9b8a7b897b8ba98a798b598b8a9a9b84021214098ba85bab8a9a9b8ba98b598b89791425142 1 5 (75234492447175) box8145_15_gram1 box8145_15_gram10
private theorem box8145_15_gram0_checked : box8145_15_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_15_start = true :=
  Tree.checkToFrom_split_eq box8145_15_gram0_run box8145_15_gram0_left_eq box8145_15_gram0_right_eq box8145_15_gram1_checked box8145_15_gram10_checked

def box8145_15 : CoherenceTree 12 := .box box8145_15_gram0

theorem box8145_15_checked : box8145_15.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box8145_15_gram0)
    box8145_15_start_eq box8145_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
