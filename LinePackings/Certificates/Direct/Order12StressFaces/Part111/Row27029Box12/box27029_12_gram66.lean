module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram65_left.bind (run row27029Orientation.signs 5 0xa051a053a3b873b8a3b5))).map Grid.toRows)
private def box27029_12_gram66_run0 : Option (Grid 12) := box27029_12_gram66_run0Rows.map Grid.ofRows
private theorem box27029_12_gram66_run0_eq : (box27029_12_gram65_left.bind (run row27029Orientation.signs 5 0xa051a053a3b873b8a3b5)) = box27029_12_gram66_run0 := by decide +kernel

private theorem box27029_12_gram66_run : box27029_12_gram65_left.bind (run row27029Orientation.signs 5 0xa051a053a3b873b8a3b5) = box27029_12_gram66_run0 :=
  box27029_12_gram66_run0_eq

private def box27029_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram66_run0 0 0 1 11 (146092255298003) false).map Grid.toRows)
private def box27029_12_gram66_left : Option (Grid 12) := box27029_12_gram66_leftRows.map Grid.ofRows
private theorem box27029_12_gram66_left_eq : splitChild? row27029Orientation.signs box27029_12_gram66_run0 0 0 1 11 (146092255298003) false = box27029_12_gram66_left := by decide +kernel

private def box27029_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram66_run0 0 0 1 11 (146092255298003) true).map Grid.toRows)
private def box27029_12_gram66_right : Option (Grid 12) := box27029_12_gram66_rightRows.map Grid.ofRows
private theorem box27029_12_gram66_right_eq : splitChild? row27029Orientation.signs box27029_12_gram66_run0 0 0 1 11 (146092255298003) true = box27029_12_gram66_right := by decide +kernel

private def box27029_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram66_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031))).map Grid.toRows)
private def box27029_12_gram67_run0 : Option (Grid 12) := box27029_12_gram67_run0Rows.map Grid.ofRows
private theorem box27029_12_gram67_run0_eq : (box27029_12_gram66_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031)) = box27029_12_gram67_run0 := by decide +kernel

private theorem box27029_12_gram67_run : box27029_12_gram66_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031) = box27029_12_gram67_run0 :=
  box27029_12_gram67_run0_eq

private def box27029_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram67_run0 0 0 3 11 (-62968115737938) false).map Grid.toRows)
private def box27029_12_gram67_left : Option (Grid 12) := box27029_12_gram67_leftRows.map Grid.ofRows
private theorem box27029_12_gram67_left_eq : splitChild? row27029Orientation.signs box27029_12_gram67_run0 0 0 3 11 (-62968115737938) false = box27029_12_gram67_left := by decide +kernel

private def box27029_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram67_run0 0 0 3 11 (-62968115737938) true).map Grid.toRows)
private def box27029_12_gram67_right : Option (Grid 12) := box27029_12_gram67_rightRows.map Grid.ofRows
private theorem box27029_12_gram67_right_eq : splitChild? row27029Orientation.signs box27029_12_gram67_run0 0 0 3 11 (-62968115737938) true = box27029_12_gram67_right := by decide +kernel

private def box27029_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram67_left.bind (run row27029Orientation.signs 27 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3b451a341743174b8a4b384b354b3b451a4b054b0a3b873b8b04350b1b431b031))).map Grid.toRows)
private def box27029_12_gram68_run0 : Option (Grid 12) := box27029_12_gram68_run0Rows.map Grid.ofRows
private theorem box27029_12_gram68_run0_eq : (box27029_12_gram67_left.bind (run row27029Orientation.signs 27 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3b451a341743174b8a4b384b354b3b451a4b054b0a3b873b8b04350b1b431b031)) = box27029_12_gram68_run0 := by decide +kernel

private theorem box27029_12_gram68_run : box27029_12_gram67_left.bind (run row27029Orientation.signs 27 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3b451a341743174b8a4b384b354b3b451a4b054b0a3b873b8b04350b1b431b031) = box27029_12_gram68_run0 :=
  box27029_12_gram68_run0_eq

def box27029_12_gram68 : Tree 12 := .close 27 0xba43b47174baa3b874a5ba75a4b3b78373a5a3b4a4b3b451a341743174b8a4b384b354b3b451a4b054b0a3b873b8b04350b1b431b031
private theorem box27029_12_gram68_checked : box27029_12_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram68_run (by decide +kernel)

private def box27029_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram67_right.bind (run row27029Orientation.signs 10 0xa4b354b3b451541050b1a4b0a3b8b053b043b431))).map Grid.toRows)
private def box27029_12_gram69_run0 : Option (Grid 12) := box27029_12_gram69_run0Rows.map Grid.ofRows
private theorem box27029_12_gram69_run0_eq : (box27029_12_gram67_right.bind (run row27029Orientation.signs 10 0xa4b354b3b451541050b1a4b0a3b8b053b043b431)) = box27029_12_gram69_run0 := by decide +kernel

private theorem box27029_12_gram69_run : box27029_12_gram67_right.bind (run row27029Orientation.signs 10 0xa4b354b3b451541050b1a4b0a3b8b053b043b431) = box27029_12_gram69_run0 :=
  box27029_12_gram69_run0_eq

private def box27029_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram69_run0 0 0 1 11 (135675872859563) false).map Grid.toRows)
private def box27029_12_gram69_left : Option (Grid 12) := box27029_12_gram69_leftRows.map Grid.ofRows
private theorem box27029_12_gram69_left_eq : splitChild? row27029Orientation.signs box27029_12_gram69_run0 0 0 1 11 (135675872859563) false = box27029_12_gram69_left := by decide +kernel

private def box27029_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram69_run0 0 0 1 11 (135675872859563) true).map Grid.toRows)
private def box27029_12_gram69_right : Option (Grid 12) := box27029_12_gram69_rightRows.map Grid.ofRows
private theorem box27029_12_gram69_right_eq : splitChild? row27029Orientation.signs box27029_12_gram69_run0 0 0 1 11 (135675872859563) true = box27029_12_gram69_right := by decide +kernel

private def box27029_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram69_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b574a573a5ba75a3b4a4b384b374b3b783a2536372b4313250b41074a573a5a3b4a4b350b1b451a341b0315410a4b3b053b04376b153b150b1b451a341b431b031))).map Grid.toRows)
private def box27029_12_gram70_run0 : Option (Grid 12) := box27029_12_gram70_run0Rows.map Grid.ofRows
private theorem box27029_12_gram70_run0_eq : (box27029_12_gram69_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b574a573a5ba75a3b4a4b384b374b3b783a2536372b4313250b41074a573a5a3b4a4b350b1b451a341b0315410a4b3b053b04376b153b150b1b451a341b431b031)) = box27029_12_gram70_run0 := by decide +kernel

private def box27029_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram70_run0.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b5))).map Grid.toRows)
private def box27029_12_gram70_run32 : Option (Grid 12) := box27029_12_gram70_run32Rows.map Grid.ofRows
private theorem box27029_12_gram70_run32_eq : (box27029_12_gram70_run0.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b5)) = box27029_12_gram70_run32 := by decide +kernel

private def box27029_12_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram70_run32.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9))).map Grid.toRows)
private def box27029_12_gram70_run64 : Option (Grid 12) := box27029_12_gram70_run64Rows.map Grid.ofRows
private theorem box27029_12_gram70_run64_eq : (box27029_12_gram70_run32.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9)) = box27029_12_gram70_run64 := by decide +kernel

private def box27029_12_gram70_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram70_run64.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0))).map Grid.toRows)
private def box27029_12_gram70_run96 : Option (Grid 12) := box27029_12_gram70_run96Rows.map Grid.ofRows
private theorem box27029_12_gram70_run96_eq : (box27029_12_gram70_run64.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0)) = box27029_12_gram70_run96 := by decide +kernel

private def box27029_12_gram70_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram70_run96.bind (run row27029Orientation.signs 16 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a9))).map Grid.toRows)
private def box27029_12_gram70_run128 : Option (Grid 12) := box27029_12_gram70_run128Rows.map Grid.ofRows
private theorem box27029_12_gram70_run128_eq : (box27029_12_gram70_run96.bind (run row27029Orientation.signs 16 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a9)) = box27029_12_gram70_run128 := by decide +kernel

private theorem box27029_12_gram70_run : box27029_12_gram69_left.bind (run row27029Orientation.signs 144 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b574a573a5ba75a3b4a4b384b374b3b783a2536372b4313250b41074a573a5a3b4a4b350b1b451a341b0315410a4b3b053b04376b153b150b1b451a341b431b031) = box27029_12_gram70_run128 :=
  run_from_eq row27029Orientation.signs 32 112 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b574a573a5ba75a3b4a4b384b374b3b783a2536372b4313250b41074a573a5a3b4a4b350b1b451a341b0315410a4b3b053b04376b153b150b1b451a341b431b031 box27029_12_gram70_run0_eq (run_from_eq row27029Orientation.signs 32 80 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b5 box27029_12_gram70_run32_eq (run_from_eq row27029Orientation.signs 32 48 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9 box27029_12_gram70_run64_eq (run_from_eq row27029Orientation.signs 32 16 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0 box27029_12_gram70_run96_eq (box27029_12_gram70_run128_eq))))

def box27029_12_gram70 : Tree 12 := .close 144 0x642064a942b660b4a694a6b3a4b3b253637276427481b4714280325074ba64a942a9a3b853b8b7a885a782a781b571b573a5b785ba75a8758275a3b4a8b3a6b385b3a4b384b380a3b783a25392536372a072764270b19341704142b0b4a084a0325074ba64a942a9a3b853b885a7b2a752a773a5ba75a3b463b4a0b491a4a8b3a6b3a4b3a1b395a380a3b7838273a2539253a07270b19341704185ba74ba64a9a3b852a7a1b573a5ba75a3b491a4a8b3a6b3a4b395a3b783a25363529341a3b852a7a1b573a5ba75a3b495a491a4a8b3a4b3b783a25380437481a3b852a7a1b574a573a5ba75a3b4a4b384b374b3b783a2536372b4313250b41074a573a5a3b4a4b350b1b451a341b0315410a4b3b053b04376b153b150b1b451a341b431b031
private theorem box27029_12_gram70_checked : box27029_12_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram70_run (by decide +kernel)

private def box27029_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram69_right.bind (run row27029Orientation.signs 32 0xa340a32032a773a5a3b4a0b4a253a07270417431703174ba73b852a771b574a573a5ba75a3b4a4b3b783a253b4513250541073b873a5a3b4a4b350b1b781b451b051a341b431b031))).map Grid.toRows)
private def box27029_12_gram71_run0 : Option (Grid 12) := box27029_12_gram71_run0Rows.map Grid.ofRows
private theorem box27029_12_gram71_run0_eq : (box27029_12_gram69_right.bind (run row27029Orientation.signs 32 0xa340a32032a773a5a3b4a0b4a253a07270417431703174ba73b852a771b574a573a5ba75a3b4a4b3b783a253b4513250541073b873a5a3b4a4b350b1b781b451b051a341b431b031)) = box27029_12_gram71_run0 := by decide +kernel

private def box27029_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram71_run0.bind (run row27029Orientation.signs 4 0xa340a32032a773a5))).map Grid.toRows)
private def box27029_12_gram71_run32 : Option (Grid 12) := box27029_12_gram71_run32Rows.map Grid.ofRows
private theorem box27029_12_gram71_run32_eq : (box27029_12_gram71_run0.bind (run row27029Orientation.signs 4 0xa340a32032a773a5)) = box27029_12_gram71_run32 := by decide +kernel

private theorem box27029_12_gram71_run : box27029_12_gram69_right.bind (run row27029Orientation.signs 36 0xa340a32032a773a5a3b4a0b4a253a07270417431703174ba73b852a771b574a573a5ba75a3b4a4b3b783a253b4513250541073b873a5a3b4a4b350b1b781b451b051a341b431b031) = box27029_12_gram71_run32 :=
  run_from_eq row27029Orientation.signs 32 4 0xa340a32032a773a5a3b4a0b4a253a07270417431703174ba73b852a771b574a573a5ba75a3b4a4b3b783a253b4513250541073b873a5a3b4a4b350b1b781b451b051a341b431b031 box27029_12_gram71_run0_eq (box27029_12_gram71_run32_eq)

def box27029_12_gram71 : Tree 12 := .close 36 0xa340a32032a773a5a3b4a0b4a253a07270417431703174ba73b852a771b574a573a5ba75a3b4a4b3b783a253b4513250541073b873a5a3b4a4b350b1b781b451b051a341b431b031
private theorem box27029_12_gram71_checked : box27029_12_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram71_run (by decide +kernel)

def box27029_12_gram69 : Tree 12 := .split 10 0xa4b354b3b451541050b1a4b0a3b8b053b043b431 1 11 (135675872859563) box27029_12_gram70 box27029_12_gram71
private theorem box27029_12_gram69_checked : box27029_12_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram69_run box27029_12_gram69_left_eq box27029_12_gram69_right_eq box27029_12_gram70_checked box27029_12_gram71_checked

def box27029_12_gram67 : Tree 12 := .split 5 0xb4515410a1b550b1b031 3 11 (-62968115737938) box27029_12_gram68 box27029_12_gram69
private theorem box27029_12_gram67_checked : box27029_12_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram67_run box27029_12_gram67_left_eq box27029_12_gram67_right_eq box27029_12_gram68_checked box27029_12_gram69_checked

private def box27029_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram66_right.bind (run row27029Orientation.signs 15 0x43b1b4a0a0727031a2b073b871b570b5b275a0b450b1b781b051b431b031))).map Grid.toRows)
private def box27029_12_gram72_run0 : Option (Grid 12) := box27029_12_gram72_run0Rows.map Grid.ofRows
private theorem box27029_12_gram72_run0_eq : (box27029_12_gram66_right.bind (run row27029Orientation.signs 15 0x43b1b4a0a0727031a2b073b871b570b5b275a0b450b1b781b051b431b031)) = box27029_12_gram72_run0 := by decide +kernel

private theorem box27029_12_gram72_run : box27029_12_gram66_right.bind (run row27029Orientation.signs 15 0x43b1b4a0a0727031a2b073b871b570b5b275a0b450b1b781b051b431b031) = box27029_12_gram72_run0 :=
  box27029_12_gram72_run0_eq

def box27029_12_gram72 : Tree 12 := .close 15 0x43b1b4a0a0727031a2b073b871b570b5b275a0b450b1b781b051b431b031
private theorem box27029_12_gram72_checked : box27029_12_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram72_run (by decide +kernel)

def box27029_12_gram66 : Tree 12 := .split 5 0xa051a053a3b873b8a3b5 1 11 (146092255298003) box27029_12_gram67 box27029_12_gram72
theorem box27029_12_gram66_checked : box27029_12_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram66_run box27029_12_gram66_left_eq box27029_12_gram66_right_eq box27029_12_gram67_checked box27029_12_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
