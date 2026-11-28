module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram30_left.bind (run row21995Orientation.signs 3 0x738570325310))).map Grid.toRows)
private def box21995_8_gram31_run0 : Option (Grid 12) := box21995_8_gram31_run0Rows.map Grid.ofRows
private theorem box21995_8_gram31_run0_eq : (box21995_8_gram30_left.bind (run row21995Orientation.signs 3 0x738570325310)) = box21995_8_gram31_run0 := by decide +kernel

private theorem box21995_8_gram31_run : box21995_8_gram30_left.bind (run row21995Orientation.signs 3 0x738570325310) = box21995_8_gram31_run0 :=
  box21995_8_gram31_run0_eq

private def box21995_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram31_run0 0 0 1 11 (80006588117722) false).map Grid.toRows)
private def box21995_8_gram31_left : Option (Grid 12) := box21995_8_gram31_leftRows.map Grid.ofRows
private theorem box21995_8_gram31_left_eq : splitChild? row21995Orientation.signs box21995_8_gram31_run0 0 0 1 11 (80006588117722) false = box21995_8_gram31_left := by decide +kernel

private def box21995_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram31_run0 0 0 1 11 (80006588117722) true).map Grid.toRows)
private def box21995_8_gram31_right : Option (Grid 12) := box21995_8_gram31_rightRows.map Grid.ofRows
private theorem box21995_8_gram31_right_eq : splitChild? row21995Orientation.signs box21995_8_gram31_run0 0 0 1 11 (80006588117722) true = box21995_8_gram31_right := by decide +kernel

private def box21995_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram31_left.bind (run row21995Orientation.signs 4 0xb690b720b251b051))).map Grid.toRows)
private def box21995_8_gram32_run0 : Option (Grid 12) := box21995_8_gram32_run0Rows.map Grid.ofRows
private theorem box21995_8_gram32_run0_eq : (box21995_8_gram31_left.bind (run row21995Orientation.signs 4 0xb690b720b251b051)) = box21995_8_gram32_run0 := by decide +kernel

private theorem box21995_8_gram32_run : box21995_8_gram31_left.bind (run row21995Orientation.signs 4 0xb690b720b251b051) = box21995_8_gram32_run0 :=
  box21995_8_gram32_run0_eq

private def box21995_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram32_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram32_left : Option (Grid 12) := box21995_8_gram32_leftRows.map Grid.ofRows
private theorem box21995_8_gram32_left_eq : splitChild? row21995Orientation.signs box21995_8_gram32_run0 0 0 0 5 (174862264382303) false = box21995_8_gram32_left := by decide +kernel

private def box21995_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram32_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram32_right : Option (Grid 12) := box21995_8_gram32_rightRows.map Grid.ofRows
private theorem box21995_8_gram32_right_eq : splitChild? row21995Orientation.signs box21995_8_gram32_run0 0 0 0 5 (174862264382303) true = box21995_8_gram32_right := by decide +kernel

private def box21995_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram32_left.bind (run row21995Orientation.signs 32 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781b251a6b0b460213071203210a1b8a8b7a187a08773857053a8b2a0b275327132b781b251b690213071203210738582538153715380537053b051325021505310))).map Grid.toRows)
private def box21995_8_gram33_run0 : Option (Grid 12) := box21995_8_gram33_run0Rows.map Grid.ofRows
private theorem box21995_8_gram33_run0_eq : (box21995_8_gram32_left.bind (run row21995Orientation.signs 32 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781b251a6b0b460213071203210a1b8a8b7a187a08773857053a8b2a0b275327132b781b251b690213071203210738582538153715380537053b051325021505310)) = box21995_8_gram33_run0 := by decide +kernel

private def box21995_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram33_run0.bind (run row21995Orientation.signs 32 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781))).map Grid.toRows)
private def box21995_8_gram33_run32 : Option (Grid 12) := box21995_8_gram33_run32Rows.map Grid.ofRows
private theorem box21995_8_gram33_run32_eq : (box21995_8_gram33_run0.bind (run row21995Orientation.signs 32 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781)) = box21995_8_gram33_run32 := by decide +kernel

private def box21995_8_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram33_run32.bind (run row21995Orientation.signs 32 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532))).map Grid.toRows)
private def box21995_8_gram33_run64 : Option (Grid 12) := box21995_8_gram33_run64Rows.map Grid.ofRows
private theorem box21995_8_gram33_run64_eq : (box21995_8_gram33_run32.bind (run row21995Orientation.signs 32 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532)) = box21995_8_gram33_run64 := by decide +kernel

private def box21995_8_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram33_run64.bind (run row21995Orientation.signs 8 0x862181baa1b882a7a287a1b481b46184))).map Grid.toRows)
private def box21995_8_gram33_run96 : Option (Grid 12) := box21995_8_gram33_run96Rows.map Grid.ofRows
private theorem box21995_8_gram33_run96_eq : (box21995_8_gram33_run64.bind (run row21995Orientation.signs 8 0x862181baa1b882a7a287a1b481b46184)) = box21995_8_gram33_run96 := by decide +kernel

private theorem box21995_8_gram33_run : box21995_8_gram32_left.bind (run row21995Orientation.signs 104 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781b251a6b0b460213071203210a1b8a8b7a187a08773857053a8b2a0b275327132b781b251b690213071203210738582538153715380537053b051325021505310) = box21995_8_gram33_run96 :=
  run_from_eq row21995Orientation.signs 32 72 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781b251a6b0b460213071203210a1b8a8b7a187a08773857053a8b2a0b275327132b781b251b690213071203210738582538153715380537053b051325021505310 box21995_8_gram33_run0_eq (run_from_eq row21995Orientation.signs 32 40 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781 box21995_8_gram33_run32_eq (run_from_eq row21995Orientation.signs 32 8 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532 box21995_8_gram33_run64_eq (box21995_8_gram33_run96_eq)))

def box21995_8_gram33 : Tree 12 := .close 104 0x862181baa1b882a7a287a1b481b46184a2648264a8b1a6b186b184b142b1b481b460864084ba81ba61a4a16484b140b1b4a1a6b0b460a164a0b18451a0514051a6b0a1b884a7a587a16461b286727532a8b174b154b1a0b1b4a1b251a051a6b0b460213032107385a164a5b1a0b1a0514051a6b076b021303210a1b8a8b7a087a164705361b2a0b27532a5b154b1b781b251a6b0b460213071203210a1b8a8b7a187a08773857053a8b2a0b275327132b781b251b690213071203210738582538153715380537053b051325021505310
private theorem box21995_8_gram33_checked : box21995_8_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram33_run (by decide +kernel)

private def box21995_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram32_right.bind (run row21995Orientation.signs 13 0xa8b27132b46071203210738582537053b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram34_run0 : Option (Grid 12) := box21995_8_gram34_run0Rows.map Grid.ofRows
private theorem box21995_8_gram34_run0_eq : (box21995_8_gram32_right.bind (run row21995Orientation.signs 13 0xa8b27132b46071203210738582537053b251b051325021505310)) = box21995_8_gram34_run0 := by decide +kernel

private theorem box21995_8_gram34_run : box21995_8_gram32_right.bind (run row21995Orientation.signs 13 0xa8b27132b46071203210738582537053b251b051325021505310) = box21995_8_gram34_run0 :=
  box21995_8_gram34_run0_eq

private def box21995_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram34_run0 0 0 1 11 (74229032745759) false).map Grid.toRows)
private def box21995_8_gram34_left : Option (Grid 12) := box21995_8_gram34_leftRows.map Grid.ofRows
private theorem box21995_8_gram34_left_eq : splitChild? row21995Orientation.signs box21995_8_gram34_run0 0 0 1 11 (74229032745759) false = box21995_8_gram34_left := by decide +kernel

private def box21995_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram34_run0 0 0 1 11 (74229032745759) true).map Grid.toRows)
private def box21995_8_gram34_right : Option (Grid 12) := box21995_8_gram34_rightRows.map Grid.ofRows
private theorem box21995_8_gram34_right_eq : splitChild? row21995Orientation.signs box21995_8_gram34_run0 0 0 1 11 (74229032745759) true = box21995_8_gram34_right := by decide +kernel

private def box21995_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram34_left.bind (run row21995Orientation.signs 30 0xa184a164a8b1a6b184b1b4818451b46084ba81ba847561a4a16474b154b140b1a6b0b4a0b460a0b1405161b0b690a1b8a8b7a1b4a0b254b1b781b051))).map Grid.toRows)
private def box21995_8_gram35_run0 : Option (Grid 12) := box21995_8_gram35_run0Rows.map Grid.ofRows
private theorem box21995_8_gram35_run0_eq : (box21995_8_gram34_left.bind (run row21995Orientation.signs 30 0xa184a164a8b1a6b184b1b4818451b46084ba81ba847561a4a16474b154b140b1a6b0b4a0b460a0b1405161b0b690a1b8a8b7a1b4a0b254b1b781b051)) = box21995_8_gram35_run0 := by decide +kernel

private theorem box21995_8_gram35_run : box21995_8_gram34_left.bind (run row21995Orientation.signs 30 0xa184a164a8b1a6b184b1b4818451b46084ba81ba847561a4a16474b154b140b1a6b0b4a0b460a0b1405161b0b690a1b8a8b7a1b4a0b254b1b781b051) = box21995_8_gram35_run0 :=
  box21995_8_gram35_run0_eq

def box21995_8_gram35 : Tree 12 := .close 30 0xa184a164a8b1a6b184b1b4818451b46084ba81ba847561a4a16474b154b140b1a6b0b4a0b460a0b1405161b0b690a1b8a8b7a1b4a0b254b1b781b051
private theorem box21995_8_gram35_checked : box21995_8_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram35_run (by decide +kernel)

private def box21995_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram34_right.bind (run row21995Orientation.signs 24 0x4051a3b87385a1b4753254b1b46073854051b690908398b3a3b2753254b1b460b310738582538053753285b1b251b051))).map Grid.toRows)
private def box21995_8_gram36_run0 : Option (Grid 12) := box21995_8_gram36_run0Rows.map Grid.ofRows
private theorem box21995_8_gram36_run0_eq : (box21995_8_gram34_right.bind (run row21995Orientation.signs 24 0x4051a3b87385a1b4753254b1b46073854051b690908398b3a3b2753254b1b460b310738582538053753285b1b251b051)) = box21995_8_gram36_run0 := by decide +kernel

private theorem box21995_8_gram36_run : box21995_8_gram34_right.bind (run row21995Orientation.signs 24 0x4051a3b87385a1b4753254b1b46073854051b690908398b3a3b2753254b1b460b310738582538053753285b1b251b051) = box21995_8_gram36_run0 :=
  box21995_8_gram36_run0_eq

private def box21995_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram36_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram36_left : Option (Grid 12) := box21995_8_gram36_leftRows.map Grid.ofRows
private theorem box21995_8_gram36_left_eq : splitChild? row21995Orientation.signs box21995_8_gram36_run0 0 0 0 5 (180237354702070) false = box21995_8_gram36_left := by decide +kernel

private def box21995_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram36_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram36_right : Option (Grid 12) := box21995_8_gram36_rightRows.map Grid.ofRows
private theorem box21995_8_gram36_right_eq : splitChild? row21995Orientation.signs box21995_8_gram36_run0 0 0 0 5 (180237354702070) true = box21995_8_gram36_right := by decide +kernel

private def box21995_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram36_left.bind (run row21995Orientation.signs 32 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153b73285b1b7814051a6b061b0b690b460b3103210a1b8a187a087738598b3815380537053a8b2a0b27532713254b182b1b351b251b0514051b460325021505310))).map Grid.toRows)
private def box21995_8_gram37_run0 : Option (Grid 12) := box21995_8_gram37_run0Rows.map Grid.ofRows
private theorem box21995_8_gram37_run0_eq : (box21995_8_gram36_left.bind (run row21995Orientation.signs 32 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153b73285b1b7814051a6b061b0b690b460b3103210a1b8a187a087738598b3815380537053a8b2a0b27532713254b182b1b351b251b0514051b460325021505310)) = box21995_8_gram37_run0 := by decide +kernel

private def box21995_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram37_run0.bind (run row21995Orientation.signs 17 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153))).map Grid.toRows)
private def box21995_8_gram37_run32 : Option (Grid 12) := box21995_8_gram37_run32Rows.map Grid.ofRows
private theorem box21995_8_gram37_run32_eq : (box21995_8_gram37_run0.bind (run row21995Orientation.signs 17 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153)) = box21995_8_gram37_run32 := by decide +kernel

private theorem box21995_8_gram37_run : box21995_8_gram36_left.bind (run row21995Orientation.signs 49 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153b73285b1b7814051a6b061b0b690b460b3103210a1b8a187a087738598b3815380537053a8b2a0b27532713254b182b1b351b251b0514051b460325021505310) = box21995_8_gram37_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153b73285b1b7814051a6b061b0b690b460b3103210a1b8a187a087738598b3815380537053a8b2a0b27532713254b182b1b351b251b0514051b460325021505310 box21995_8_gram37_run0_eq (box21995_8_gram37_run32_eq)

def box21995_8_gram37 : Tree 12 := .close 49 0xb0646072764276b142b140b1b4a1b690b490946074baa1b8a8b761a4a16490838153b73285b1b7814051a6b061b0b690b460b3103210a1b8a187a087738598b3815380537053a8b2a0b27532713254b182b1b351b251b0514051b460325021505310
private theorem box21995_8_gram37_checked : box21995_8_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram37_run (by decide +kernel)

private def box21995_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram36_right.bind (run row21995Orientation.signs 26 0xa164a6b061b0b690a1b8a8b7a0949083a0b1b781a1b8a1b498b3a8b2a0b2a1327132a2b1b351b251b051b4609460325021505310))).map Grid.toRows)
private def box21995_8_gram38_run0 : Option (Grid 12) := box21995_8_gram38_run0Rows.map Grid.ofRows
private theorem box21995_8_gram38_run0_eq : (box21995_8_gram36_right.bind (run row21995Orientation.signs 26 0xa164a6b061b0b690a1b8a8b7a0949083a0b1b781a1b8a1b498b3a8b2a0b2a1327132a2b1b351b251b051b4609460325021505310)) = box21995_8_gram38_run0 := by decide +kernel

private theorem box21995_8_gram38_run : box21995_8_gram36_right.bind (run row21995Orientation.signs 26 0xa164a6b061b0b690a1b8a8b7a0949083a0b1b781a1b8a1b498b3a8b2a0b2a1327132a2b1b351b251b051b4609460325021505310) = box21995_8_gram38_run0 :=
  box21995_8_gram38_run0_eq

def box21995_8_gram38 : Tree 12 := .close 26 0xa164a6b061b0b690a1b8a8b7a0949083a0b1b781a1b8a1b498b3a8b2a0b2a1327132a2b1b351b251b051b4609460325021505310
private theorem box21995_8_gram38_checked : box21995_8_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram38_run (by decide +kernel)

def box21995_8_gram36 : Tree 12 := .split 24 0x4051a3b87385a1b4753254b1b46073854051b690908398b3a3b2753254b1b460b310738582538053753285b1b251b051 0 5 (180237354702070) box21995_8_gram37 box21995_8_gram38
private theorem box21995_8_gram36_checked : box21995_8_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram36_run box21995_8_gram36_left_eq box21995_8_gram36_right_eq box21995_8_gram37_checked box21995_8_gram38_checked

def box21995_8_gram34 : Tree 12 := .split 13 0xa8b27132b46071203210738582537053b251b051325021505310 1 11 (74229032745759) box21995_8_gram35 box21995_8_gram36
private theorem box21995_8_gram34_checked : box21995_8_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram34_run box21995_8_gram34_left_eq box21995_8_gram34_right_eq box21995_8_gram35_checked box21995_8_gram36_checked

def box21995_8_gram32 : Tree 12 := .split 4 0xb690b720b251b051 0 5 (174862264382303) box21995_8_gram33 box21995_8_gram34
private theorem box21995_8_gram32_checked : box21995_8_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram32_run box21995_8_gram32_left_eq box21995_8_gram32_right_eq box21995_8_gram33_checked box21995_8_gram34_checked

private theorem box21995_8_gram39_run : box21995_8_gram31_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram31_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram31_right

private def box21995_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram31_right 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram39_left : Option (Grid 12) := box21995_8_gram39_leftRows.map Grid.ofRows
private theorem box21995_8_gram39_left_eq : splitChild? row21995Orientation.signs box21995_8_gram31_right 0 0 0 5 (174862264382303) false = box21995_8_gram39_left := by decide +kernel

private def box21995_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram31_right 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram39_right : Option (Grid 12) := box21995_8_gram39_rightRows.map Grid.ofRows
private theorem box21995_8_gram39_right_eq : splitChild? row21995Orientation.signs box21995_8_gram31_right 0 0 0 5 (174862264382303) true = box21995_8_gram39_right := by decide +kernel

private def box21995_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram39_left.bind (run row21995Orientation.signs 31 0xb7812130a8b7a0877385a0b2b732753271323210a8b77385b781b251b3217532713221303210b6902130b72032107385815380537053b251b05121505310))).map Grid.toRows)
private def box21995_8_gram40_run0 : Option (Grid 12) := box21995_8_gram40_run0Rows.map Grid.ofRows
private theorem box21995_8_gram40_run0_eq : (box21995_8_gram39_left.bind (run row21995Orientation.signs 31 0xb7812130a8b7a0877385a0b2b732753271323210a8b77385b781b251b3217532713221303210b6902130b72032107385815380537053b251b05121505310)) = box21995_8_gram40_run0 := by decide +kernel

private theorem box21995_8_gram40_run : box21995_8_gram39_left.bind (run row21995Orientation.signs 31 0xb7812130a8b7a0877385a0b2b732753271323210a8b77385b781b251b3217532713221303210b6902130b72032107385815380537053b251b05121505310) = box21995_8_gram40_run0 :=
  box21995_8_gram40_run0_eq

private def box21995_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram40_run0 0 0 1 11 (85784143489685) false).map Grid.toRows)
private def box21995_8_gram40_left : Option (Grid 12) := box21995_8_gram40_leftRows.map Grid.ofRows
private theorem box21995_8_gram40_left_eq : splitChild? row21995Orientation.signs box21995_8_gram40_run0 0 0 1 11 (85784143489685) false = box21995_8_gram40_left := by decide +kernel

private def box21995_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram40_run0 0 0 1 11 (85784143489685) true).map Grid.toRows)
private def box21995_8_gram40_right : Option (Grid 12) := box21995_8_gram40_rightRows.map Grid.ofRows
private theorem box21995_8_gram40_right_eq : splitChild? row21995Orientation.signs box21995_8_gram40_run0 0 0 1 11 (85784143489685) true = box21995_8_gram40_right := by decide +kernel

private def box21995_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram40_left.bind (run row21995Orientation.signs 25 0xb261b69061a49083a6b0a1b8a08798b3815380537053a8b185b1a0b1b690b310a1b8a8b7a187a16461b2b781b251b051a6b0))).map Grid.toRows)
private def box21995_8_gram41_run0 : Option (Grid 12) := box21995_8_gram41_run0Rows.map Grid.ofRows
private theorem box21995_8_gram41_run0_eq : (box21995_8_gram40_left.bind (run row21995Orientation.signs 25 0xb261b69061a49083a6b0a1b8a08798b3815380537053a8b185b1a0b1b690b310a1b8a8b7a187a16461b2b781b251b051a6b0)) = box21995_8_gram41_run0 := by decide +kernel

private theorem box21995_8_gram41_run : box21995_8_gram40_left.bind (run row21995Orientation.signs 25 0xb261b69061a49083a6b0a1b8a08798b3815380537053a8b185b1a0b1b690b310a1b8a8b7a187a16461b2b781b251b051a6b0) = box21995_8_gram41_run0 :=
  box21995_8_gram41_run0_eq

def box21995_8_gram41 : Tree 12 := .close 25 0xb261b69061a49083a6b0a1b8a08798b3815380537053a8b185b1a0b1b690b310a1b8a8b7a187a16461b2b781b251b051a6b0
private theorem box21995_8_gram41_checked : box21995_8_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram41_run (by decide +kernel)

private def box21995_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram40_right.bind (run row21995Orientation.signs 32 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a06481538053705365b261b2b7327532713285b1a091a6b091b0b690b460b310a8b7a0877385a16498b381538053705361b2a0b2b732753285b1b351b251b051b321a6b0))).map Grid.toRows)
private def box21995_8_gram42_run0 : Option (Grid 12) := box21995_8_gram42_run0Rows.map Grid.ofRows
private theorem box21995_8_gram42_run0_eq : (box21995_8_gram40_right.bind (run row21995Orientation.signs 32 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a06481538053705365b261b2b7327532713285b1a091a6b091b0b690b460b310a8b7a0877385a16498b381538053705361b2a0b2b732753285b1b351b251b051b321a6b0)) = box21995_8_gram42_run0 := by decide +kernel

private def box21995_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram42_run0.bind (run row21995Orientation.signs 32 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a0648153))).map Grid.toRows)
private def box21995_8_gram42_run32 : Option (Grid 12) := box21995_8_gram42_run32Rows.map Grid.ofRows
private theorem box21995_8_gram42_run32_eq : (box21995_8_gram42_run0.bind (run row21995Orientation.signs 32 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a0648153)) = box21995_8_gram42_run32 := by decide +kernel

private def box21995_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram42_run32.bind (run row21995Orientation.signs 6 0xa17571a4a16475327132a5b1))).map Grid.toRows)
private def box21995_8_gram42_run64 : Option (Grid 12) := box21995_8_gram42_run64Rows.map Grid.ofRows
private theorem box21995_8_gram42_run64_eq : (box21995_8_gram42_run32.bind (run row21995Orientation.signs 6 0xa17571a4a16475327132a5b1)) = box21995_8_gram42_run64 := by decide +kernel

private theorem box21995_8_gram42_run : box21995_8_gram40_right.bind (run row21995Orientation.signs 70 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a06481538053705365b261b2b7327532713285b1a091a6b091b0b690b460b310a8b7a0877385a16498b381538053705361b2a0b2b732753285b1b351b251b051b321a6b0) = box21995_8_gram42_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a06481538053705365b261b2b7327532713285b1a091a6b091b0b690b460b310a8b7a0877385a16498b381538053705361b2a0b2b732753285b1b351b251b051b321a6b0 box21995_8_gram42_run0_eq (run_from_eq row21995Orientation.signs 32 6 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a0648153 box21995_8_gram42_run32_eq (box21995_8_gram42_run64_eq))

def box21995_8_gram42 : Tree 12 := .close 70 0xa17571a4a16475327132a5b174b1b4a1b7817321a6b0b69071baa1b8a587a0877385a164908360727652b73275327032a8b198b185b1a0b1a6b074baa1b8a8b7a187a0877385a164a06481538053705365b261b2b7327532713285b1a091a6b091b0b690b460b310a8b7a0877385a16498b381538053705361b2a0b2b732753285b1b351b251b051b321a6b0
private theorem box21995_8_gram42_checked : box21995_8_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram42_run (by decide +kernel)

def box21995_8_gram40 : Tree 12 := .split 31 0xb7812130a8b7a0877385a0b2b732753271323210a8b77385b781b251b3217532713221303210b6902130b72032107385815380537053b251b05121505310 1 11 (85784143489685) box21995_8_gram41 box21995_8_gram42
private theorem box21995_8_gram40_checked : box21995_8_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram40_run box21995_8_gram40_left_eq box21995_8_gram40_right_eq box21995_8_gram41_checked box21995_8_gram42_checked

private def box21995_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram39_right.bind (run row21995Orientation.signs 8 0xb72071207053b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram43_run0 : Option (Grid 12) := box21995_8_gram43_run0Rows.map Grid.ofRows
private theorem box21995_8_gram43_run0_eq : (box21995_8_gram39_right.bind (run row21995Orientation.signs 8 0xb72071207053b251b051325021505310)) = box21995_8_gram43_run0 := by decide +kernel

private theorem box21995_8_gram43_run : box21995_8_gram39_right.bind (run row21995Orientation.signs 8 0xb72071207053b251b051325021505310) = box21995_8_gram43_run0 :=
  box21995_8_gram43_run0_eq

private def box21995_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram43_run0 0 0 1 11 (85784143489685) false).map Grid.toRows)
private def box21995_8_gram43_left : Option (Grid 12) := box21995_8_gram43_leftRows.map Grid.ofRows
private theorem box21995_8_gram43_left_eq : splitChild? row21995Orientation.signs box21995_8_gram43_run0 0 0 1 11 (85784143489685) false = box21995_8_gram43_left := by decide +kernel

private def box21995_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram43_run0 0 0 1 11 (85784143489685) true).map Grid.toRows)
private def box21995_8_gram43_right : Option (Grid 12) := box21995_8_gram43_rightRows.map Grid.ofRows
private theorem box21995_8_gram43_right_eq : splitChild? row21995Orientation.signs box21995_8_gram43_run0 0 0 1 11 (85784143489685) true = box21995_8_gram43_right := by decide +kernel

private def box21995_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram43_left.bind (run row21995Orientation.signs 31 0x40518475753274b154b1b781b460738571534051753254b1b46073854051753254b1b4604051b690908354b1b460738598b3b690b3108253805385b1b051))).map Grid.toRows)
private def box21995_8_gram44_run0 : Option (Grid 12) := box21995_8_gram44_run0Rows.map Grid.ofRows
private theorem box21995_8_gram44_run0_eq : (box21995_8_gram43_left.bind (run row21995Orientation.signs 31 0x40518475753274b154b1b781b460738571534051753254b1b46073854051753254b1b4604051b690908354b1b460738598b3b690b3108253805385b1b051)) = box21995_8_gram44_run0 := by decide +kernel

private theorem box21995_8_gram44_run : box21995_8_gram43_left.bind (run row21995Orientation.signs 31 0x40518475753274b154b1b781b460738571534051753254b1b46073854051753254b1b4604051b690908354b1b460738598b3b690b3108253805385b1b051) = box21995_8_gram44_run0 :=
  box21995_8_gram44_run0_eq

private def box21995_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram44_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram44_left : Option (Grid 12) := box21995_8_gram44_leftRows.map Grid.ofRows
private theorem box21995_8_gram44_left_eq : splitChild? row21995Orientation.signs box21995_8_gram44_run0 0 0 0 5 (180237354702070) false = box21995_8_gram44_left := by decide +kernel

private def box21995_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram44_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram44_right : Option (Grid 12) := box21995_8_gram44_rightRows.map Grid.ofRows
private theorem box21995_8_gram44_right_eq : splitChild? row21995Orientation.signs box21995_8_gram44_run0 0 0 0 5 (180237354702070) true = box21995_8_gram44_right := by decide +kernel

private def box21995_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram44_left.bind (run row21995Orientation.signs 32 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a1877385a094a164a0649083815361b2b7327532b781a6b0b690b460946071203210a087738598b380537053a8b2a0b275327132b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_8_gram45_run0 : Option (Grid 12) := box21995_8_gram45_run0Rows.map Grid.ofRows
private theorem box21995_8_gram45_run0_eq : (box21995_8_gram44_left.bind (run row21995Orientation.signs 32 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a1877385a094a164a0649083815361b2b7327532b781a6b0b690b460946071203210a087738598b380537053a8b2a0b275327132b351b251b0514051325021505310)) = box21995_8_gram45_run0 := by decide +kernel

private def box21995_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram45_run0.bind (run row21995Orientation.signs 18 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a187))).map Grid.toRows)
private def box21995_8_gram45_run32 : Option (Grid 12) := box21995_8_gram45_run32Rows.map Grid.ofRows
private theorem box21995_8_gram45_run32_eq : (box21995_8_gram45_run0.bind (run row21995Orientation.signs 18 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a187)) = box21995_8_gram45_run32 := by decide +kernel

private theorem box21995_8_gram45_run : box21995_8_gram44_left.bind (run row21995Orientation.signs 50 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a1877385a094a164a0649083815361b2b7327532b781a6b0b690b460946071203210a087738598b380537053a8b2a0b275327132b351b251b0514051325021505310) = box21995_8_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a1877385a094a164a0649083815361b2b7327532b781a6b0b690b460946071203210a087738598b380537053a8b2a0b275327132b351b251b0514051325021505310 box21995_8_gram45_run0_eq (box21995_8_gram45_run32_eq)

def box21995_8_gram45 : Tree 12 := .close 50 0xb175b7a471a4a16461b2753274b1b4a1b781a6b0b690b490946074ba71baa1b8a8b7a1877385a094a164a0649083815361b2b7327532b781a6b0b690b460946071203210a087738598b380537053a8b2a0b275327132b351b251b0514051325021505310
private theorem box21995_8_gram45_checked : box21995_8_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram45_run (by decide +kernel)

private def box21995_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram44_right.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053a8b2b7327532713285b1b78184514051a6b0b460b3103210a087738598b38253815380537053a8b261b2a0b27532713254b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_8_gram46_run0 : Option (Grid 12) := box21995_8_gram46_run0Rows.map Grid.ofRows
private theorem box21995_8_gram46_run0_eq : (box21995_8_gram44_right.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053a8b2b7327532713285b1b78184514051a6b0b460b3103210a087738598b38253815380537053a8b261b2a0b27532713254b1b351b251b051b460325021505310)) = box21995_8_gram46_run0 := by decide +kernel

private def box21995_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram46_run0.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053))).map Grid.toRows)
private def box21995_8_gram46_run32 : Option (Grid 12) := box21995_8_gram46_run32Rows.map Grid.ofRows
private theorem box21995_8_gram46_run32_eq : (box21995_8_gram46_run0.bind (run row21995Orientation.signs 32 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053)) = box21995_8_gram46_run32 := by decide +kernel

private def box21995_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram46_run32.bind (run row21995Orientation.signs 6 0x7462764276b142b1b7a1b481))).map Grid.toRows)
private def box21995_8_gram46_run64 : Option (Grid 12) := box21995_8_gram46_run64Rows.map Grid.ofRows
private theorem box21995_8_gram46_run64_eq : (box21995_8_gram46_run32.bind (run row21995Orientation.signs 6 0x7462764276b142b1b7a1b481)) = box21995_8_gram46_run64 := by decide +kernel

private theorem box21995_8_gram46_run : box21995_8_gram44_right.bind (run row21995Orientation.signs 70 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053a8b2b7327532713285b1b78184514051a6b0b460b3103210a087738598b38253815380537053a8b261b2a0b27532713254b1b351b251b051b460325021505310) = box21995_8_gram46_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053a8b2b7327532713285b1b78184514051a6b0b460b3103210a087738598b38253815380537053a8b261b2a0b27532713254b1b351b251b051b460325021505310 box21995_8_gram46_run0_eq (run_from_eq row21995Orientation.signs 32 6 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053 box21995_8_gram46_run32_eq (box21995_8_gram46_run64_eq))

def box21995_8_gram46 : Tree 12 := .close 70 0x7462764276b142b1b7a1b481b69084ba74baa18771a461a4a194a1649083b7327132a8b184b174b1b4a1a6b091b0b690b490946074baa1b8a8b7a187a0877385a16498b39083815380537053a8b2b7327532713285b1b78184514051a6b0b460b3103210a087738598b38253815380537053a8b261b2a0b27532713254b1b351b251b051b460325021505310
private theorem box21995_8_gram46_checked : box21995_8_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram46_run (by decide +kernel)

def box21995_8_gram44 : Tree 12 := .split 31 0x40518475753274b154b1b781b460738571534051753254b1b46073854051753254b1b4604051b690908354b1b460738598b3b690b3108253805385b1b051 0 5 (180237354702070) box21995_8_gram45 box21995_8_gram46
private theorem box21995_8_gram44_checked : box21995_8_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram44_run box21995_8_gram44_left_eq box21995_8_gram44_right_eq box21995_8_gram45_checked box21995_8_gram46_checked

private def box21995_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram43_right.bind (run row21995Orientation.signs 13 0x7385b69090837532738598b37532b31073858253805385b1b051))).map Grid.toRows)
private def box21995_8_gram47_run0 : Option (Grid 12) := box21995_8_gram47_run0Rows.map Grid.ofRows
private theorem box21995_8_gram47_run0_eq : (box21995_8_gram43_right.bind (run row21995Orientation.signs 13 0x7385b69090837532738598b37532b31073858253805385b1b051)) = box21995_8_gram47_run0 := by decide +kernel

private theorem box21995_8_gram47_run : box21995_8_gram43_right.bind (run row21995Orientation.signs 13 0x7385b69090837532738598b37532b31073858253805385b1b051) = box21995_8_gram47_run0 :=
  box21995_8_gram47_run0_eq

private def box21995_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram47_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram47_left : Option (Grid 12) := box21995_8_gram47_leftRows.map Grid.ofRows
private theorem box21995_8_gram47_left_eq : splitChild? row21995Orientation.signs box21995_8_gram47_run0 0 0 0 5 (180237354702070) false = box21995_8_gram47_left := by decide +kernel

private def box21995_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram47_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram47_right : Option (Grid 12) := box21995_8_gram47_rightRows.map Grid.ofRows
private theorem box21995_8_gram47_right_eq : splitChild? row21995Orientation.signs box21995_8_gram47_run0 0 0 0 5 (180237354702070) true = box21995_8_gram47_right := by decide +kernel

private def box21995_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram47_left.bind (run row21995Orientation.signs 32 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385a164908381538053705361b2b7327532713285b14051a6b0b6903210a087738598b3815380537053a8b2a0b2753254b182b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_8_gram48_run0 : Option (Grid 12) := box21995_8_gram48_run0Rows.map Grid.ofRows
private theorem box21995_8_gram48_run0_eq : (box21995_8_gram47_left.bind (run row21995Orientation.signs 32 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385a164908381538053705361b2b7327532713285b14051a6b0b6903210a087738598b3815380537053a8b2a0b2753254b182b1b351b251b051b460325021505310)) = box21995_8_gram48_run0 := by decide +kernel

private def box21995_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram48_run0.bind (run row21995Orientation.signs 28 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385))).map Grid.toRows)
private def box21995_8_gram48_run32 : Option (Grid 12) := box21995_8_gram48_run32Rows.map Grid.ofRows
private theorem box21995_8_gram48_run32_eq : (box21995_8_gram48_run0.bind (run row21995Orientation.signs 28 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385)) = box21995_8_gram48_run32 := by decide +kernel

private theorem box21995_8_gram48_run : box21995_8_gram47_left.bind (run row21995Orientation.signs 60 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385a164908381538053705361b2b7327532713285b14051a6b0b6903210a087738598b3815380537053a8b2a0b2753254b182b1b351b251b051b460325021505310) = box21995_8_gram48_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385a164908381538053705361b2b7327532713285b14051a6b0b6903210a087738598b3815380537053a8b2a0b2753254b182b1b351b251b051b460325021505310 box21995_8_gram48_run0_eq (box21995_8_gram48_run32_eq)

def box21995_8_gram48 : Tree 12 := .close 60 0x7541753174ba54ba71baa1b8a58771b57385a16461b27532a8b1a5b185b1a891b781b751a6b0a1b091b0b690b490946071baa187a0877385a164908381538053705361b2b7327532713285b14051a6b0b6903210a087738598b3815380537053a8b2a0b2753254b182b1b351b251b051b460325021505310
private theorem box21995_8_gram48_checked : box21995_8_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram48_run (by decide +kernel)

private def box21995_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram47_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091a6b091b0b690b4909460a187a0877385a16490837053a8b27532713285b1a6b03210a087738598b380b3825381537053a8b261b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram49_run0 : Option (Grid 12) := box21995_8_gram49_run0Rows.map Grid.ofRows
private theorem box21995_8_gram49_run0_eq : (box21995_8_gram47_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091a6b091b0b690b4909460a187a0877385a16490837053a8b27532713285b1a6b03210a087738598b380b3825381537053a8b261b2a0b2b351b251b05121505310)) = box21995_8_gram49_run0 := by decide +kernel

private def box21995_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram49_run0.bind (run row21995Orientation.signs 26 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091))).map Grid.toRows)
private def box21995_8_gram49_run32 : Option (Grid 12) := box21995_8_gram49_run32Rows.map Grid.ofRows
private theorem box21995_8_gram49_run32_eq : (box21995_8_gram49_run0.bind (run row21995Orientation.signs 26 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091)) = box21995_8_gram49_run32 := by decide +kernel

private theorem box21995_8_gram49_run : box21995_8_gram47_right.bind (run row21995Orientation.signs 58 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091a6b091b0b690b4909460a187a0877385a16490837053a8b27532713285b1a6b03210a087738598b380b3825381537053a8b261b2a0b2b351b251b05121505310) = box21995_8_gram49_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091a6b091b0b690b4909460a187a0877385a16490837053a8b27532713285b1a6b03210a087738598b380b3825381537053a8b261b2a0b2b351b251b05121505310 box21995_8_gram49_run0_eq (box21995_8_gram49_run32_eq)

def box21995_8_gram49 : Tree 12 := .close 58 0xb175b7a471a4a164753274b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164815361b2b73275327132a0b1a891a0914091a6b091b0b690b4909460a187a0877385a16490837053a8b27532713285b1a6b03210a087738598b380b3825381537053a8b261b2a0b2b351b251b05121505310
private theorem box21995_8_gram49_checked : box21995_8_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram49_run (by decide +kernel)

def box21995_8_gram47 : Tree 12 := .split 13 0x7385b69090837532738598b37532b31073858253805385b1b051 0 5 (180237354702070) box21995_8_gram48 box21995_8_gram49
private theorem box21995_8_gram47_checked : box21995_8_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram47_run box21995_8_gram47_left_eq box21995_8_gram47_right_eq box21995_8_gram48_checked box21995_8_gram49_checked

def box21995_8_gram43 : Tree 12 := .split 8 0xb72071207053b251b051325021505310 1 11 (85784143489685) box21995_8_gram44 box21995_8_gram47
private theorem box21995_8_gram43_checked : box21995_8_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram43_run box21995_8_gram43_left_eq box21995_8_gram43_right_eq box21995_8_gram44_checked box21995_8_gram47_checked

def box21995_8_gram39 : Tree 12 := .split 0 0x0 0 5 (174862264382303) box21995_8_gram40 box21995_8_gram43
private theorem box21995_8_gram39_checked : box21995_8_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram39_run box21995_8_gram39_left_eq box21995_8_gram39_right_eq box21995_8_gram40_checked box21995_8_gram43_checked

def box21995_8_gram31 : Tree 12 := .split 3 0x738570325310 1 11 (80006588117722) box21995_8_gram32 box21995_8_gram39
theorem box21995_8_gram31_checked : box21995_8_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram31_run box21995_8_gram31_left_eq box21995_8_gram31_right_eq box21995_8_gram32_checked box21995_8_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
