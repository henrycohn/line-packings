module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram37_left.bind (run row21995Orientation.signs 5 0xb690b720b310b251b051))).map Grid.toRows)
private def box21995_10_gram38_run0 : Option (Grid 12) := box21995_10_gram38_run0Rows.map Grid.ofRows
private theorem box21995_10_gram38_run0_eq : (box21995_10_gram37_left.bind (run row21995Orientation.signs 5 0xb690b720b310b251b051)) = box21995_10_gram38_run0 := by decide +kernel

private theorem box21995_10_gram38_run : box21995_10_gram37_left.bind (run row21995Orientation.signs 5 0xb690b720b310b251b051) = box21995_10_gram38_run0 :=
  box21995_10_gram38_run0_eq

private def box21995_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram38_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram38_left : Option (Grid 12) := box21995_10_gram38_leftRows.map Grid.ofRows
private theorem box21995_10_gram38_left_eq : splitChild? row21995Orientation.signs box21995_10_gram38_run0 0 0 0 5 (175620698837816) false = box21995_10_gram38_left := by decide +kernel

private def box21995_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram38_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram38_right : Option (Grid 12) := box21995_10_gram38_rightRows.map Grid.ofRows
private theorem box21995_10_gram38_right_eq : splitChild? row21995Orientation.signs box21995_10_gram38_run0 0 0 0 5 (175620698837816) true = box21995_10_gram38_right := by decide +kernel

private def box21995_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram38_left.bind (run row21995Orientation.signs 32 0x21303210a1b8a8b7a0b27132b781b251a051213071203210a1b8a8b77132a5b1b781213071203210a1b8a8b7a1877385a8b27132b781b251b690213071203210825371537053b05121505310))).map Grid.toRows)
private def box21995_10_gram39_run0 : Option (Grid 12) := box21995_10_gram39_run0Rows.map Grid.ofRows
private theorem box21995_10_gram39_run0_eq : (box21995_10_gram38_left.bind (run row21995Orientation.signs 32 0x21303210a1b8a8b7a0b27132b781b251a051213071203210a1b8a8b77132a5b1b781213071203210a1b8a8b7a1877385a8b27132b781b251b690213071203210825371537053b05121505310)) = box21995_10_gram39_run0 := by decide +kernel

private def box21995_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram39_run0.bind (run row21995Orientation.signs 6 0x21303210a1b8a8b7a0b27132))).map Grid.toRows)
private def box21995_10_gram39_run32 : Option (Grid 12) := box21995_10_gram39_run32Rows.map Grid.ofRows
private theorem box21995_10_gram39_run32_eq : (box21995_10_gram39_run0.bind (run row21995Orientation.signs 6 0x21303210a1b8a8b7a0b27132)) = box21995_10_gram39_run32 := by decide +kernel

private theorem box21995_10_gram39_run : box21995_10_gram38_left.bind (run row21995Orientation.signs 38 0x21303210a1b8a8b7a0b27132b781b251a051213071203210a1b8a8b77132a5b1b781213071203210a1b8a8b7a1877385a8b27132b781b251b690213071203210825371537053b05121505310) = box21995_10_gram39_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x21303210a1b8a8b7a0b27132b781b251a051213071203210a1b8a8b77132a5b1b781213071203210a1b8a8b7a1877385a8b27132b781b251b690213071203210825371537053b05121505310 box21995_10_gram39_run0_eq (box21995_10_gram39_run32_eq)

private def box21995_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram39_run32 0 0 1 11 (75345417407991) false).map Grid.toRows)
private def box21995_10_gram39_left : Option (Grid 12) := box21995_10_gram39_leftRows.map Grid.ofRows
private theorem box21995_10_gram39_left_eq : splitChild? row21995Orientation.signs box21995_10_gram39_run32 0 0 1 11 (75345417407991) false = box21995_10_gram39_left := by decide +kernel

private def box21995_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram39_run32 0 0 1 11 (75345417407991) true).map Grid.toRows)
private def box21995_10_gram39_right : Option (Grid 12) := box21995_10_gram39_rightRows.map Grid.ofRows
private theorem box21995_10_gram39_right_eq : splitChild? row21995Orientation.signs box21995_10_gram39_run32 0 0 1 11 (75345417407991) true = box21995_10_gram39_right := by decide +kernel

private def box21995_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram39_left.bind (run row21995Orientation.signs 20 0xb261b62161a4a6b161a4a164a6b0a0b1a16461b2a6b0b690b210a1b8a8b7a0b2a0b1b781b251b051))).map Grid.toRows)
private def box21995_10_gram40_run0 : Option (Grid 12) := box21995_10_gram40_run0Rows.map Grid.ofRows
private theorem box21995_10_gram40_run0_eq : (box21995_10_gram39_left.bind (run row21995Orientation.signs 20 0xb261b62161a4a6b161a4a164a6b0a0b1a16461b2a6b0b690b210a1b8a8b7a0b2a0b1b781b251b051)) = box21995_10_gram40_run0 := by decide +kernel

private theorem box21995_10_gram40_run : box21995_10_gram39_left.bind (run row21995Orientation.signs 20 0xb261b62161a4a6b161a4a164a6b0a0b1a16461b2a6b0b690b210a1b8a8b7a0b2a0b1b781b251b051) = box21995_10_gram40_run0 :=
  box21995_10_gram40_run0_eq

def box21995_10_gram40 : Tree 12 := .close 20 0xb261b62161a4a6b161a4a164a6b0a0b1a16461b2a6b0b690b210a1b8a8b7a0b2a0b1b781b251b051
private theorem box21995_10_gram40_checked : box21995_10_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram40_run (by decide +kernel)

private def box21995_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram39_right.bind (run row21995Orientation.signs 32 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8a1648253813285b1a0b1a051a6b0a1b8a164825361b28132a8b1a5b185b1a0b1a6b0b690b210a1b8a8b7a1648253815361b2a0b285b1a0b1b781b251b051a6b0))).map Grid.toRows)
private def box21995_10_gram41_run0 : Option (Grid 12) := box21995_10_gram41_run0Rows.map Grid.ofRows
private theorem box21995_10_gram41_run0_eq : (box21995_10_gram39_right.bind (run row21995Orientation.signs 32 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8a1648253813285b1a0b1a051a6b0a1b8a164825361b28132a8b1a5b185b1a0b1a6b0b690b210a1b8a8b7a1648253815361b2a0b285b1a0b1b781b251b051a6b0)) = box21995_10_gram41_run0 := by decide +kernel

private def box21995_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram41_run0.bind (run row21995Orientation.signs 16 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8))).map Grid.toRows)
private def box21995_10_gram41_run32 : Option (Grid 12) := box21995_10_gram41_run32Rows.map Grid.ofRows
private theorem box21995_10_gram41_run32_eq : (box21995_10_gram41_run0.bind (run row21995Orientation.signs 16 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8)) = box21995_10_gram41_run32 := by decide +kernel

private theorem box21995_10_gram41_run : box21995_10_gram39_right.bind (run row21995Orientation.signs 48 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8a1648253813285b1a0b1a051a6b0a1b8a164825361b28132a8b1a5b185b1a0b1a6b0b690b210a1b8a8b7a1648253815361b2a0b285b1a0b1b781b251b051a6b0) = box21995_10_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8a1648253813285b1a0b1a051a6b0a1b8a164825361b28132a8b1a5b185b1a0b1a6b0b690b210a1b8a8b7a1648253815361b2a0b285b1a0b1b781b251b051a6b0 box21995_10_gram41_run0_eq (box21995_10_gram41_run32_eq)

def box21995_10_gram41 : Tree 12 := .close 48 0xb261b62161a4a6b1a1b861a4a164a6b181baa1b861a4a1648132a8b1a6b0a1b8a1648253813285b1a0b1a051a6b0a1b8a164825361b28132a8b1a5b185b1a0b1a6b0b690b210a1b8a8b7a1648253815361b2a0b285b1a0b1b781b251b051a6b0
private theorem box21995_10_gram41_checked : box21995_10_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram41_run (by decide +kernel)

def box21995_10_gram39 : Tree 12 := .split 38 0x21303210a1b8a8b7a0b27132b781b251a051213071203210a1b8a8b77132a5b1b781213071203210a1b8a8b7a1877385a8b27132b781b251b690213071203210825371537053b05121505310 1 11 (75345417407991) box21995_10_gram40 box21995_10_gram41
private theorem box21995_10_gram39_checked : box21995_10_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram39_run box21995_10_gram39_left_eq box21995_10_gram39_right_eq box21995_10_gram40_checked box21995_10_gram41_checked

private def box21995_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram38_right.bind (run row21995Orientation.signs 13 0xa187a8b7b78171327120321073857053a3b2b351b25121505310))).map Grid.toRows)
private def box21995_10_gram42_run0 : Option (Grid 12) := box21995_10_gram42_run0Rows.map Grid.ofRows
private theorem box21995_10_gram42_run0_eq : (box21995_10_gram38_right.bind (run row21995Orientation.signs 13 0xa187a8b7b78171327120321073857053a3b2b351b25121505310)) = box21995_10_gram42_run0 := by decide +kernel

private theorem box21995_10_gram42_run : box21995_10_gram38_right.bind (run row21995Orientation.signs 13 0xa187a8b7b78171327120321073857053a3b2b351b25121505310) = box21995_10_gram42_run0 :=
  box21995_10_gram42_run0_eq

private def box21995_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram42_run0 0 0 1 11 (75345417407991) false).map Grid.toRows)
private def box21995_10_gram42_left : Option (Grid 12) := box21995_10_gram42_leftRows.map Grid.ofRows
private theorem box21995_10_gram42_left_eq : splitChild? row21995Orientation.signs box21995_10_gram42_run0 0 0 1 11 (75345417407991) false = box21995_10_gram42_left := by decide +kernel

private def box21995_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram42_run0 0 0 1 11 (75345417407991) true).map Grid.toRows)
private def box21995_10_gram42_right : Option (Grid 12) := box21995_10_gram42_rightRows.map Grid.ofRows
private theorem box21995_10_gram42_right_eq : splitChild? row21995Orientation.signs box21995_10_gram42_run0 0 0 1 11 (75345417407991) true = box21995_10_gram42_right := by decide +kernel

private def box21995_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram42_left.bind (run row21995Orientation.signs 32 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b061b0b4a0b690b460a164908374b1a0b14051a6b0a1b598b3a53254b1a2b1a0b161b0b690b460b310a1b8a8b7a1b58053a3b2a0b2a532a2b1b781b351b251b051))).map Grid.toRows)
private def box21995_10_gram43_run0 : Option (Grid 12) := box21995_10_gram43_run0Rows.map Grid.ofRows
private theorem box21995_10_gram43_run0_eq : (box21995_10_gram42_left.bind (run row21995Orientation.signs 32 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b061b0b4a0b690b460a164908374b1a0b14051a6b0a1b598b3a53254b1a2b1a0b161b0b690b460b310a1b8a8b7a1b58053a3b2a0b2a532a2b1b781b351b251b051)) = box21995_10_gram43_run0 := by decide +kernel

private def box21995_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram43_run0.bind (run row21995Orientation.signs 32 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b0))).map Grid.toRows)
private def box21995_10_gram43_run32 : Option (Grid 12) := box21995_10_gram43_run32Rows.map Grid.ofRows
private theorem box21995_10_gram43_run32_eq : (box21995_10_gram43_run0.bind (run row21995Orientation.signs 32 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b0)) = box21995_10_gram43_run32 := by decide +kernel

private def box21995_10_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram43_run32.bind (run row21995Orientation.signs 24 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b1))).map Grid.toRows)
private def box21995_10_gram43_run64 : Option (Grid 12) := box21995_10_gram43_run64Rows.map Grid.ofRows
private theorem box21995_10_gram43_run64_eq : (box21995_10_gram43_run32.bind (run row21995Orientation.signs 24 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b1)) = box21995_10_gram43_run64 := by decide +kernel

private theorem box21995_10_gram43_run : box21995_10_gram42_left.bind (run row21995Orientation.signs 88 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b061b0b4a0b690b460a164908374b1a0b14051a6b0a1b598b3a53254b1a2b1a0b161b0b690b460b310a1b8a8b7a1b58053a3b2a0b2a532a2b1b781b351b251b051) = box21995_10_gram43_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b061b0b4a0b690b460a164908374b1a0b14051a6b0a1b598b3a53254b1a2b1a0b161b0b690b460b310a1b8a8b7a1b58053a3b2a0b2a532a2b1b781b351b251b051 box21995_10_gram43_run0_eq (run_from_eq row21995Orientation.signs 32 24 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b0 box21995_10_gram43_run32_eq (box21995_10_gram43_run64_eq))

def box21995_10_gram43 : Tree 12 := .close 88 0x8631862161b0b69021608240631084ba81ba63b9a1b842b64286b265a1b481b461b460b4b68465849083825386b185b165b184b154b140b1b4818641b4609840b64084ba81baa1b461a484b140b1b4a18451b4609460a16486b140b1b4a1a6b0b460a1b884a7a164a8b1a0b140b1a6b061b0b4a0b690b460a164908374b1a0b14051a6b0a1b598b3a53254b1a2b1a0b161b0b690b460b310a1b8a8b7a1b58053a3b2a0b2a532a2b1b781b351b251b051
private theorem box21995_10_gram43_checked : box21995_10_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram43_run (by decide +kernel)

private def box21995_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram42_right.bind (run row21995Orientation.signs 6 0xa3b898b3b310825385b1b051))).map Grid.toRows)
private def box21995_10_gram44_run0 : Option (Grid 12) := box21995_10_gram44_run0Rows.map Grid.ofRows
private theorem box21995_10_gram44_run0_eq : (box21995_10_gram42_right.bind (run row21995Orientation.signs 6 0xa3b898b3b310825385b1b051)) = box21995_10_gram44_run0 := by decide +kernel

private theorem box21995_10_gram44_run : box21995_10_gram42_right.bind (run row21995Orientation.signs 6 0xa3b898b3b310825385b1b051) = box21995_10_gram44_run0 :=
  box21995_10_gram44_run0_eq

private def box21995_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram44_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram44_left : Option (Grid 12) := box21995_10_gram44_leftRows.map Grid.ofRows
private theorem box21995_10_gram44_left_eq : splitChild? row21995Orientation.signs box21995_10_gram44_run0 0 0 0 5 (180992528717309) false = box21995_10_gram44_left := by decide +kernel

private def box21995_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram44_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram44_right : Option (Grid 12) := box21995_10_gram44_rightRows.map Grid.ofRows
private theorem box21995_10_gram44_right_eq : splitChild? row21995Orientation.signs box21995_10_gram44_run0 0 0 0 5 (180992528717309) true = box21995_10_gram44_right := by decide +kernel

private def box21995_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram44_left.bind (run row21995Orientation.signs 32 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b07120b310a1b8a187a08798b3815380537053a8b261b2a0b2713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram45_run0 : Option (Grid 12) := box21995_10_gram45_run0Rows.map Grid.ofRows
private theorem box21995_10_gram45_run0_eq : (box21995_10_gram44_left.bind (run row21995Orientation.signs 32 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b07120b310a1b8a187a08798b3815380537053a8b261b2a0b2713282b1b351b251b051325021505310)) = box21995_10_gram45_run0 := by decide +kernel

private def box21995_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram45_run0.bind (run row21995Orientation.signs 19 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083))).map Grid.toRows)
private def box21995_10_gram45_run32 : Option (Grid 12) := box21995_10_gram45_run32Rows.map Grid.ofRows
private theorem box21995_10_gram45_run32_eq : (box21995_10_gram45_run0.bind (run row21995Orientation.signs 19 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083)) = box21995_10_gram45_run32 := by decide +kernel

private theorem box21995_10_gram45_run : box21995_10_gram44_left.bind (run row21995Orientation.signs 51 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b07120b310a1b8a187a08798b3815380537053a8b261b2a0b2713282b1b351b251b051325021505310) = box21995_10_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b07120b310a1b8a187a08798b3815380537053a8b261b2a0b2713282b1b351b251b051325021505310 box21995_10_gram45_run0_eq (box21995_10_gram45_run32_eq)

def box21995_10_gram45 : Tree 12 := .close 51 0x21a7a28771a4a264a1648253a8b1a6b185b174b142b1b4a161b0b69081baa1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b07120b310a1b8a187a08798b3815380537053a8b261b2a0b2713282b1b351b251b051325021505310
private theorem box21995_10_gram45_checked : box21995_10_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram45_run (by decide +kernel)

private def box21995_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram44_right.bind (run row21995Orientation.signs 32 0xa1b661a4a164a6b1a64161b0b690a1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b061b0b6907120b310a1b8a18798b3a0b390838053a8b2a0b27132b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram46_run0 : Option (Grid 12) := box21995_10_gram46_run0Rows.map Grid.ofRows
private theorem box21995_10_gram46_run0_eq : (box21995_10_gram44_right.bind (run row21995Orientation.signs 32 0xa1b661a4a164a6b1a64161b0b690a1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b061b0b6907120b310a1b8a18798b3a0b390838053a8b2a0b27132b351b251b051325021505310)) = box21995_10_gram46_run0 := by decide +kernel

private def box21995_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram46_run0.bind (run row21995Orientation.signs 10 0xa1b661a4a164a6b1a64161b0b690a1b861a4a164))).map Grid.toRows)
private def box21995_10_gram46_run32 : Option (Grid 12) := box21995_10_gram46_run32Rows.map Grid.ofRows
private theorem box21995_10_gram46_run32_eq : (box21995_10_gram46_run0.bind (run row21995Orientation.signs 10 0xa1b661a4a164a6b1a64161b0b690a1b861a4a164)) = box21995_10_gram46_run32 := by decide +kernel

private theorem box21995_10_gram46_run : box21995_10_gram44_right.bind (run row21995Orientation.signs 42 0xa1b661a4a164a6b1a64161b0b690a1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b061b0b6907120b310a1b8a18798b3a0b390838053a8b2a0b27132b351b251b051325021505310) = box21995_10_gram46_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xa1b661a4a164a6b1a64161b0b690a1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b061b0b6907120b310a1b8a18798b3a0b390838053a8b2a0b27132b351b251b051325021505310 box21995_10_gram46_run0_eq (box21995_10_gram46_run32_eq)

def box21995_10_gram46 : Tree 12 := .close 42 0xa1b661a4a164a6b1a64161b0b690a1b861a4a1649083a8b1a6b061b0b690a1b8a8b7a16498b39083a0b1b781a6b061b0b6907120b310a1b8a18798b3a0b390838053a8b2a0b27132b351b251b051325021505310
private theorem box21995_10_gram46_checked : box21995_10_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram46_run (by decide +kernel)

def box21995_10_gram44 : Tree 12 := .split 6 0xa3b898b3b310825385b1b051 0 5 (180992528717309) box21995_10_gram45 box21995_10_gram46
private theorem box21995_10_gram44_checked : box21995_10_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram44_run box21995_10_gram44_left_eq box21995_10_gram44_right_eq box21995_10_gram45_checked box21995_10_gram46_checked

def box21995_10_gram42 : Tree 12 := .split 13 0xa187a8b7b78171327120321073857053a3b2b351b25121505310 1 11 (75345417407991) box21995_10_gram43 box21995_10_gram44
private theorem box21995_10_gram42_checked : box21995_10_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram42_run box21995_10_gram42_left_eq box21995_10_gram42_right_eq box21995_10_gram43_checked box21995_10_gram44_checked

def box21995_10_gram38 : Tree 12 := .split 5 0xb690b720b310b251b051 0 5 (175620698837816) box21995_10_gram39 box21995_10_gram42
theorem box21995_10_gram38_checked : box21995_10_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram38_run box21995_10_gram38_left_eq box21995_10_gram38_right_eq box21995_10_gram39_checked box21995_10_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
