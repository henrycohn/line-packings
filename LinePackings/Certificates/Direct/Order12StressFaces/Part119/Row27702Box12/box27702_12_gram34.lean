module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

/-! # Gram checks for row 27702 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_12_gram34_run : box27702_12_gram33_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram33_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram33_left

private def box27702_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram33_left 0 0 3 11 (-89529301071551) false).map Grid.toRows)
private def box27702_12_gram34_left : Option (Grid 12) := box27702_12_gram34_leftRows.map Grid.ofRows
private theorem box27702_12_gram34_left_eq : splitChild? row27702Orientation.signs box27702_12_gram33_left 0 0 3 11 (-89529301071551) false = box27702_12_gram34_left := by decide +kernel

private def box27702_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram33_left 0 0 3 11 (-89529301071551) true).map Grid.toRows)
private def box27702_12_gram34_right : Option (Grid 12) := box27702_12_gram34_rightRows.map Grid.ofRows
private theorem box27702_12_gram34_right_eq : splitChild? row27702Orientation.signs box27702_12_gram33_left 0 0 3 11 (-89529301071551) true = box27702_12_gram34_right := by decide +kernel

private def box27702_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram34_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_12_gram35_run0 : Option (Grid 12) := box27702_12_gram35_run0Rows.map Grid.ofRows
private theorem box27702_12_gram35_run0_eq : (box27702_12_gram34_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_12_gram35_run0 := by decide +kernel

private theorem box27702_12_gram35_run : box27702_12_gram34_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_12_gram35_run0 :=
  box27702_12_gram35_run0_eq

private def box27702_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram35_run0 0 0 1 11 (46629677820301) false).map Grid.toRows)
private def box27702_12_gram35_left : Option (Grid 12) := box27702_12_gram35_leftRows.map Grid.ofRows
private theorem box27702_12_gram35_left_eq : splitChild? row27702Orientation.signs box27702_12_gram35_run0 0 0 1 11 (46629677820301) false = box27702_12_gram35_left := by decide +kernel

private def box27702_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram35_run0 0 0 1 11 (46629677820301) true).map Grid.toRows)
private def box27702_12_gram35_right : Option (Grid 12) := box27702_12_gram35_rightRows.map Grid.ofRows
private theorem box27702_12_gram35_right_eq : splitChild? row27702Orientation.signs box27702_12_gram35_run0 0 0 1 11 (46629677820301) true = box27702_12_gram35_right := by decide +kernel

private theorem box27702_12_gram36_run : box27702_12_gram35_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram35_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram35_left

private def box27702_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram35_left 0 0 3 11 (-109372842547733) false).map Grid.toRows)
private def box27702_12_gram36_left : Option (Grid 12) := box27702_12_gram36_leftRows.map Grid.ofRows
private theorem box27702_12_gram36_left_eq : splitChild? row27702Orientation.signs box27702_12_gram35_left 0 0 3 11 (-109372842547733) false = box27702_12_gram36_left := by decide +kernel

private def box27702_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram35_left 0 0 3 11 (-109372842547733) true).map Grid.toRows)
private def box27702_12_gram36_right : Option (Grid 12) := box27702_12_gram36_rightRows.map Grid.ofRows
private theorem box27702_12_gram36_right_eq : splitChild? row27702Orientation.signs box27702_12_gram35_left 0 0 3 11 (-109372842547733) true = box27702_12_gram36_right := by decide +kernel

private def box27702_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram36_left.bind (run row27702Orientation.signs 32 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261826121303210613286b132612130321061323261213032106132326121b082b661b38193b263b2613210619491b361b321b063b991b898b364b3ba5343b1b031))).map Grid.toRows)
private def box27702_12_gram37_run0 : Option (Grid 12) := box27702_12_gram37_run0Rows.map Grid.ofRows
private theorem box27702_12_gram37_run0_eq : (box27702_12_gram36_left.bind (run row27702Orientation.signs 32 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261826121303210613286b132612130321061323261213032106132326121b082b661b38193b263b2613210619491b361b321b063b991b898b364b3ba5343b1b031)) = box27702_12_gram37_run0 := by decide +kernel

private def box27702_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram37_run0.bind (run row27702Orientation.signs 32 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261))).map Grid.toRows)
private def box27702_12_gram37_run32 : Option (Grid 12) := box27702_12_gram37_run32Rows.map Grid.ofRows
private theorem box27702_12_gram37_run32_eq : (box27702_12_gram37_run0.bind (run row27702Orientation.signs 32 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261)) = box27702_12_gram37_run32 := by decide +kernel

private def box27702_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram37_run32.bind (run row27702Orientation.signs 32 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a283))).map Grid.toRows)
private def box27702_12_gram37_run64 : Option (Grid 12) := box27702_12_gram37_run64Rows.map Grid.ofRows
private theorem box27702_12_gram37_run64_eq : (box27702_12_gram37_run32.bind (run row27702Orientation.signs 32 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a283)) = box27702_12_gram37_run64 := by decide +kernel

private def box27702_12_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram37_run64.bind (run row27702Orientation.signs 24 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b321))).map Grid.toRows)
private def box27702_12_gram37_run96 : Option (Grid 12) := box27702_12_gram37_run96Rows.map Grid.ofRows
private theorem box27702_12_gram37_run96_eq : (box27702_12_gram37_run64.bind (run row27702Orientation.signs 24 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b321)) = box27702_12_gram37_run96 := by decide +kernel

private theorem box27702_12_gram37_run : box27702_12_gram36_left.bind (run row27702Orientation.signs 120 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261826121303210613286b132612130321061323261213032106132326121b082b661b38193b263b2613210619491b361b321b063b991b898b364b3ba5343b1b031) = box27702_12_gram37_run96 :=
  run_from_eq row27702Orientation.signs 32 88 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261826121303210613286b132612130321061323261213032106132326121b082b661b38193b263b2613210619491b361b321b063b991b898b364b3ba5343b1b031 box27702_12_gram37_run0_eq (run_from_eq row27702Orientation.signs 32 56 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261 box27702_12_gram37_run32_eq (run_from_eq row27702Orientation.signs 32 24 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a283 box27702_12_gram37_run64_eq (box27702_12_gram37_run96_eq)))

private def box27702_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram37_run96 0 0 1 11 (37067886340761) false).map Grid.toRows)
private def box27702_12_gram37_left : Option (Grid 12) := box27702_12_gram37_leftRows.map Grid.ofRows
private theorem box27702_12_gram37_left_eq : splitChild? row27702Orientation.signs box27702_12_gram37_run96 0 0 1 11 (37067886340761) false = box27702_12_gram37_left := by decide +kernel

private def box27702_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram37_run96 0 0 1 11 (37067886340761) true).map Grid.toRows)
private def box27702_12_gram37_right : Option (Grid 12) := box27702_12_gram37_rightRows.map Grid.ofRows
private theorem box27702_12_gram37_right_eq : splitChild? row27702Orientation.signs box27702_12_gram37_run96 0 0 1 11 (37067886340761) true = box27702_12_gram37_right := by decide +kernel

private def box27702_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram37_left.bind (run row27702Orientation.signs 15 0xb49343b2b49243b142b132b1b2619241b431b2319231b321432121303210))).map Grid.toRows)
private def box27702_12_gram38_run0 : Option (Grid 12) := box27702_12_gram38_run0Rows.map Grid.ofRows
private theorem box27702_12_gram38_run0_eq : (box27702_12_gram37_left.bind (run row27702Orientation.signs 15 0xb49343b2b49243b142b132b1b2619241b431b2319231b321432121303210)) = box27702_12_gram38_run0 := by decide +kernel

private theorem box27702_12_gram38_run : box27702_12_gram37_left.bind (run row27702Orientation.signs 15 0xb49343b2b49243b142b132b1b2619241b431b2319231b321432121303210) = box27702_12_gram38_run0 :=
  box27702_12_gram38_run0_eq

def box27702_12_gram38 : Tree 12 := .close 15 0xb49343b2b49243b142b132b1b2619241b431b2319231b321432121303210
private theorem box27702_12_gram38_checked : box27702_12_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram38_run (by decide +kernel)

private def box27702_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram37_right.bind (run row27702Orientation.signs 8 0xa472a4b1a2b142b1b261ba51b4212130))).map Grid.toRows)
private def box27702_12_gram39_run0 : Option (Grid 12) := box27702_12_gram39_run0Rows.map Grid.ofRows
private theorem box27702_12_gram39_run0_eq : (box27702_12_gram37_right.bind (run row27702Orientation.signs 8 0xa472a4b1a2b142b1b261ba51b4212130)) = box27702_12_gram39_run0 := by decide +kernel

private theorem box27702_12_gram39_run : box27702_12_gram37_right.bind (run row27702Orientation.signs 8 0xa472a4b1a2b142b1b261ba51b4212130) = box27702_12_gram39_run0 :=
  box27702_12_gram39_run0_eq

def box27702_12_gram39 : Tree 12 := .close 8 0xa472a4b1a2b142b1b261ba51b4212130
private theorem box27702_12_gram39_checked : box27702_12_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram39_run (by decide +kernel)

def box27702_12_gram37 : Tree 12 := .split 120 0x42a792b691b6a486a18691b3a283a673a65373b27382b7427642a632613286b165b184b182b142b132b16481b261b32153212130321063b9a3b842a7a274a4b3a28352638163ba53a65343b2a472613286b165b184b182b152b142b132b1b261b3212130321063b9a3b842a761b3a2838163ba53613286b182b132b1b261b3212130321063b9a4b8a3b8613284b132b1b261b3212130b72032108163613286b132b1b261213032107082613232b1b261826121303210613286b132612130321061323261213032106132326121b082b661b38193b263b2613210619491b361b321b063b991b898b364b3ba5343b1b031 1 11 (37067886340761) box27702_12_gram38 box27702_12_gram39
private theorem box27702_12_gram37_checked : box27702_12_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram37_run box27702_12_gram37_left_eq box27702_12_gram37_right_eq box27702_12_gram38_checked box27702_12_gram39_checked

private def box27702_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram36_right.bind (run row27702Orientation.signs 11 0x312032b992b6b263b210321032b621b0b21063b9b031))).map Grid.toRows)
private def box27702_12_gram40_run0 : Option (Grid 12) := box27702_12_gram40_run0Rows.map Grid.ofRows
private theorem box27702_12_gram40_run0_eq : (box27702_12_gram36_right.bind (run row27702Orientation.signs 11 0x312032b992b6b263b210321032b621b0b21063b9b031)) = box27702_12_gram40_run0 := by decide +kernel

private theorem box27702_12_gram40_run : box27702_12_gram36_right.bind (run row27702Orientation.signs 11 0x312032b992b6b263b210321032b621b0b21063b9b031) = box27702_12_gram40_run0 :=
  box27702_12_gram40_run0_eq

def box27702_12_gram40 : Tree 12 := .close 11 0x312032b992b6b263b210321032b621b0b21063b9b031
private theorem box27702_12_gram40_checked : box27702_12_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram40_run (by decide +kernel)

def box27702_12_gram36 : Tree 12 := .split 0 0x0 3 11 (-109372842547733) box27702_12_gram37 box27702_12_gram40
private theorem box27702_12_gram36_checked : box27702_12_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram36_run box27702_12_gram36_left_eq box27702_12_gram36_right_eq box27702_12_gram37_checked box27702_12_gram40_checked

private def box27702_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram35_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_12_gram41_run0 : Option (Grid 12) := box27702_12_gram41_run0Rows.map Grid.ofRows
private theorem box27702_12_gram41_run0_eq : (box27702_12_gram35_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_12_gram41_run0 := by decide +kernel

private theorem box27702_12_gram41_run : box27702_12_gram35_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_12_gram41_run0 :=
  box27702_12_gram41_run0_eq

private def box27702_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram41_run0 0 0 3 11 (-109372842547733) false).map Grid.toRows)
private def box27702_12_gram41_left : Option (Grid 12) := box27702_12_gram41_leftRows.map Grid.ofRows
private theorem box27702_12_gram41_left_eq : splitChild? row27702Orientation.signs box27702_12_gram41_run0 0 0 3 11 (-109372842547733) false = box27702_12_gram41_left := by decide +kernel

private def box27702_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram41_run0 0 0 3 11 (-109372842547733) true).map Grid.toRows)
private def box27702_12_gram41_right : Option (Grid 12) := box27702_12_gram41_rightRows.map Grid.ofRows
private theorem box27702_12_gram41_right_eq : splitChild? row27702Orientation.signs box27702_12_gram41_run0 0 0 3 11 (-109372842547733) true = box27702_12_gram41_right := by decide +kernel

private def box27702_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram41_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_12_gram42_run0 : Option (Grid 12) := box27702_12_gram42_run0Rows.map Grid.ofRows
private theorem box27702_12_gram42_run0_eq : (box27702_12_gram41_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53)) = box27702_12_gram42_run0 := by decide +kernel

private theorem box27702_12_gram42_run : box27702_12_gram41_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53) = box27702_12_gram42_run0 :=
  box27702_12_gram42_run0_eq

private def box27702_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram42_run0 0 0 1 11 (56650435988222) false).map Grid.toRows)
private def box27702_12_gram42_left : Option (Grid 12) := box27702_12_gram42_leftRows.map Grid.ofRows
private theorem box27702_12_gram42_left_eq : splitChild? row27702Orientation.signs box27702_12_gram42_run0 0 0 1 11 (56650435988222) false = box27702_12_gram42_left := by decide +kernel

private def box27702_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram42_run0 0 0 1 11 (56650435988222) true).map Grid.toRows)
private def box27702_12_gram42_right : Option (Grid 12) := box27702_12_gram42_rightRows.map Grid.ofRows
private theorem box27702_12_gram42_right_eq : splitChild? row27702Orientation.signs box27702_12_gram42_run0 0 0 1 11 (56650435988222) true = box27702_12_gram42_right := by decide +kernel

private def box27702_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram42_left.bind (run row27702Orientation.signs 32 0x42a7a274a253a47252b142b1b261532121b03210a4b8ba85a25385b184b152b1b261326152b021b032108563816365b1b26121b061b3b26121b061b991b391b881b350b1b031))).map Grid.toRows)
private def box27702_12_gram43_run0 : Option (Grid 12) := box27702_12_gram43_run0Rows.map Grid.ofRows
private theorem box27702_12_gram43_run0_eq : (box27702_12_gram42_left.bind (run row27702Orientation.signs 32 0x42a7a274a253a47252b142b1b261532121b03210a4b8ba85a25385b184b152b1b261326152b021b032108563816365b1b26121b061b3b26121b061b991b391b881b350b1b031)) = box27702_12_gram43_run0 := by decide +kernel

private def box27702_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram43_run0.bind (run row27702Orientation.signs 3 0x42a7a274a253))).map Grid.toRows)
private def box27702_12_gram43_run32 : Option (Grid 12) := box27702_12_gram43_run32Rows.map Grid.ofRows
private theorem box27702_12_gram43_run32_eq : (box27702_12_gram43_run0.bind (run row27702Orientation.signs 3 0x42a7a274a253)) = box27702_12_gram43_run32 := by decide +kernel

private theorem box27702_12_gram43_run : box27702_12_gram42_left.bind (run row27702Orientation.signs 35 0x42a7a274a253a47252b142b1b261532121b03210a4b8ba85a25385b184b152b1b261326152b021b032108563816365b1b26121b061b3b26121b061b991b391b881b350b1b031) = box27702_12_gram43_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x42a7a274a253a47252b142b1b261532121b03210a4b8ba85a25385b184b152b1b261326152b021b032108563816365b1b26121b061b3b26121b061b991b391b881b350b1b031 box27702_12_gram43_run0_eq (box27702_12_gram43_run32_eq)

def box27702_12_gram43 : Tree 12 := .close 35 0x42a7a274a253a47252b142b1b261532121b03210a4b8ba85a25385b184b152b1b261326152b021b032108563816365b1b26121b061b3b26121b061b991b391b881b350b1b031
private theorem box27702_12_gram43_checked : box27702_12_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram43_run (by decide +kernel)

private def box27702_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram42_right.bind (run row27702Orientation.signs 5 0x321021b0b03184b1b041))).map Grid.toRows)
private def box27702_12_gram44_run0 : Option (Grid 12) := box27702_12_gram44_run0Rows.map Grid.ofRows
private theorem box27702_12_gram44_run0_eq : (box27702_12_gram42_right.bind (run row27702Orientation.signs 5 0x321021b0b03184b1b041)) = box27702_12_gram44_run0 := by decide +kernel

private theorem box27702_12_gram44_run : box27702_12_gram42_right.bind (run row27702Orientation.signs 5 0x321021b0b03184b1b041) = box27702_12_gram44_run0 :=
  box27702_12_gram44_run0_eq

private def box27702_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram44_run0 0 0 3 11 (-119294613285824) false).map Grid.toRows)
private def box27702_12_gram44_left : Option (Grid 12) := box27702_12_gram44_leftRows.map Grid.ofRows
private theorem box27702_12_gram44_left_eq : splitChild? row27702Orientation.signs box27702_12_gram44_run0 0 0 3 11 (-119294613285824) false = box27702_12_gram44_left := by decide +kernel

private def box27702_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram44_run0 0 0 3 11 (-119294613285824) true).map Grid.toRows)
private def box27702_12_gram44_right : Option (Grid 12) := box27702_12_gram44_rightRows.map Grid.ofRows
private theorem box27702_12_gram44_right_eq : splitChild? row27702Orientation.signs box27702_12_gram44_run0 0 0 3 11 (-119294613285824) true = box27702_12_gram44_right := by decide +kernel

private def box27702_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram44_left.bind (run row27702Orientation.signs 32 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1b261534121b061b9a4b8a1b591b3ba5354b1b261534191b0b49061b384936183908354b121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031))).map Grid.toRows)
private def box27702_12_gram45_run0 : Option (Grid 12) := box27702_12_gram45_run0Rows.map Grid.ofRows
private theorem box27702_12_gram45_run0_eq : (box27702_12_gram44_left.bind (run row27702Orientation.signs 32 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1b261534121b061b9a4b8a1b591b3ba5354b1b261534191b0b49061b384936183908354b121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031)) = box27702_12_gram45_run0 := by decide +kernel

private def box27702_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram45_run0.bind (run row27702Orientation.signs 17 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1))).map Grid.toRows)
private def box27702_12_gram45_run32 : Option (Grid 12) := box27702_12_gram45_run32Rows.map Grid.ofRows
private theorem box27702_12_gram45_run32_eq : (box27702_12_gram45_run0.bind (run row27702Orientation.signs 17 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1)) = box27702_12_gram45_run32 := by decide +kernel

private theorem box27702_12_gram45_run : box27702_12_gram44_left.bind (run row27702Orientation.signs 49 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1b261534121b061b9a4b8a1b591b3ba5354b1b261534191b0b49061b384936183908354b121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031) = box27702_12_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 17 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1b261534121b061b9a4b8a1b591b3ba5354b1b261534191b0b49061b384936183908354b121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031 box27702_12_gram45_run0_eq (box27702_12_gram45_run32_eq)

def box27702_12_gram45 : Tree 12 := .close 49 0x42a7a274a25352b1b261526142b021b03210a4b842a765b361b36193ba5353b1a2b1b261534121b061b9a4b8a1b591b3ba5354b1b261534191b0b49061b384936183908354b121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031
private theorem box27702_12_gram45_checked : box27702_12_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram45_run (by decide +kernel)

private def box27702_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram44_right.bind (run row27702Orientation.signs 32 0xb962b241924142b021b0b24042a7a25352b1b261326152b021b03210a4b891b361b38493b263b261403121b0531063b991b8618498b364b361b3849343b150b1b031))).map Grid.toRows)
private def box27702_12_gram46_run0 : Option (Grid 12) := box27702_12_gram46_run0Rows.map Grid.ofRows
private theorem box27702_12_gram46_run0_eq : (box27702_12_gram44_right.bind (run row27702Orientation.signs 32 0xb962b241924142b021b0b24042a7a25352b1b261326152b021b03210a4b891b361b38493b263b261403121b0531063b991b8618498b364b361b3849343b150b1b031)) = box27702_12_gram46_run0 := by decide +kernel

private def box27702_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram46_run0.bind (run row27702Orientation.signs 1 0xb962))).map Grid.toRows)
private def box27702_12_gram46_run32 : Option (Grid 12) := box27702_12_gram46_run32Rows.map Grid.ofRows
private theorem box27702_12_gram46_run32_eq : (box27702_12_gram46_run0.bind (run row27702Orientation.signs 1 0xb962)) = box27702_12_gram46_run32 := by decide +kernel

private theorem box27702_12_gram46_run : box27702_12_gram44_right.bind (run row27702Orientation.signs 33 0xb962b241924142b021b0b24042a7a25352b1b261326152b021b03210a4b891b361b38493b263b261403121b0531063b991b8618498b364b361b3849343b150b1b031) = box27702_12_gram46_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb962b241924142b021b0b24042a7a25352b1b261326152b021b03210a4b891b361b38493b263b261403121b0531063b991b8618498b364b361b3849343b150b1b031 box27702_12_gram46_run0_eq (box27702_12_gram46_run32_eq)

def box27702_12_gram46 : Tree 12 := .close 33 0xb962b241924142b021b0b24042a7a25352b1b261326152b021b03210a4b891b361b38493b263b261403121b0531063b991b8618498b364b361b3849343b150b1b031
private theorem box27702_12_gram46_checked : box27702_12_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram46_run (by decide +kernel)

def box27702_12_gram44 : Tree 12 := .split 5 0x321021b0b03184b1b041 3 11 (-119294613285824) box27702_12_gram45 box27702_12_gram46
private theorem box27702_12_gram44_checked : box27702_12_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram44_run box27702_12_gram44_left_eq box27702_12_gram44_right_eq box27702_12_gram45_checked box27702_12_gram46_checked

def box27702_12_gram42 : Tree 12 := .split 5 0x61b363b9a3b898b3ba53 1 11 (56650435988222) box27702_12_gram43 box27702_12_gram44
private theorem box27702_12_gram42_checked : box27702_12_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram42_run box27702_12_gram42_left_eq box27702_12_gram42_right_eq box27702_12_gram43_checked box27702_12_gram44_checked

private def box27702_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram41_right.bind (run row27702Orientation.signs 32 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b86132326121303210613232612130321092b6856352638163613265b1326152b021b061b3b263b2613210619486b365b391b361b321b063b991b898b364b381b343b150b1b031))).map Grid.toRows)
private def box27702_12_gram47_run0 : Option (Grid 12) := box27702_12_gram47_run0Rows.map Grid.ofRows
private theorem box27702_12_gram47_run0_eq : (box27702_12_gram41_right.bind (run row27702Orientation.signs 32 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b86132326121303210613232612130321092b6856352638163613265b1326152b021b061b3b263b2613210619486b365b391b361b321b063b991b898b364b381b343b150b1b031)) = box27702_12_gram47_run0 := by decide +kernel

private def box27702_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram47_run0.bind (run row27702Orientation.signs 32 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b8613232612130))).map Grid.toRows)
private def box27702_12_gram47_run32 : Option (Grid 12) := box27702_12_gram47_run32Rows.map Grid.ofRows
private theorem box27702_12_gram47_run32_eq : (box27702_12_gram47_run0.bind (run row27702Orientation.signs 32 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b8613232612130)) = box27702_12_gram47_run32 := by decide +kernel

private def box27702_12_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram47_run32.bind (run row27702Orientation.signs 32 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130))).map Grid.toRows)
private def box27702_12_gram47_run64 : Option (Grid 12) := box27702_12_gram47_run64Rows.map Grid.ofRows
private theorem box27702_12_gram47_run64_eq : (box27702_12_gram47_run32.bind (run row27702Orientation.signs 32 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130)) = box27702_12_gram47_run64 := by decide +kernel

private def box27702_12_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram47_run64.bind (run row27702Orientation.signs 19 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba32))).map Grid.toRows)
private def box27702_12_gram47_run96 : Option (Grid 12) := box27702_12_gram47_run96Rows.map Grid.ofRows
private theorem box27702_12_gram47_run96_eq : (box27702_12_gram47_run64.bind (run row27702Orientation.signs 19 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba32)) = box27702_12_gram47_run96 := by decide +kernel

private theorem box27702_12_gram47_run : box27702_12_gram41_right.bind (run row27702Orientation.signs 115 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b86132326121303210613232612130321092b6856352638163613265b1326152b021b061b3b263b2613210619486b365b391b361b321b063b991b898b364b381b343b150b1b031) = box27702_12_gram47_run96 :=
  run_from_eq row27702Orientation.signs 32 83 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b86132326121303210613232612130321092b6856352638163613265b1326152b021b061b3b263b2613210619486b365b391b361b321b063b991b898b364b381b343b150b1b031 box27702_12_gram47_run0_eq (run_from_eq row27702Orientation.signs 32 51 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b8613232612130 box27702_12_gram47_run32_eq (run_from_eq row27702Orientation.signs 32 19 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130 box27702_12_gram47_run64_eq (box27702_12_gram47_run96_eq)))

def box27702_12_gram47 : Tree 12 := .close 115 0xa9729742924192314231432121303210a9b842a791b6ba85a27498b391b38563a253a472ba3285b152b142b15361b2613261b3212130321063b9a4b8a3b842a7ba8565b361b385638163ba53a253b132613286b185b165b184b152b132b1b261b32153212130321063b9a4b8a3b8ba8565b38163ba53613286b185b184b152b1b2613261b321532121303210a2958163613286b152b1b261326121303210a9b86132326121303210613232612130321092b6856352638163613265b1326152b021b061b3b263b2613210619486b365b391b361b321b063b991b898b364b381b343b150b1b031
private theorem box27702_12_gram47_checked : box27702_12_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram47_run (by decide +kernel)

def box27702_12_gram41 : Tree 12 := .split 1 0xb041 3 11 (-109372842547733) box27702_12_gram42 box27702_12_gram47
private theorem box27702_12_gram41_checked : box27702_12_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram41_run box27702_12_gram41_left_eq box27702_12_gram41_right_eq box27702_12_gram42_checked box27702_12_gram47_checked

def box27702_12_gram35 : Tree 12 := .split 1 0xba53 1 11 (46629677820301) box27702_12_gram36 box27702_12_gram41
private theorem box27702_12_gram35_checked : box27702_12_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram35_run box27702_12_gram35_left_eq box27702_12_gram35_right_eq box27702_12_gram36_checked box27702_12_gram41_checked

private def box27702_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram34_right.bind (run row27702Orientation.signs 32 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210b26332b121303210b29632b12130321092b6b296b38632b121b063b992b6b296b38663b992b6b386b21086b9b09498b39143b031403143b963b8b386b04343b1))).map Grid.toRows)
private def box27702_12_gram48_run0 : Option (Grid 12) := box27702_12_gram48_run0Rows.map Grid.ofRows
private theorem box27702_12_gram48_run0_eq : (box27702_12_gram34_right.bind (run row27702Orientation.signs 32 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210b26332b121303210b29632b12130321092b6b296b38632b121b063b992b6b296b38663b992b6b386b21086b9b09498b39143b031403143b963b8b386b04343b1)) = box27702_12_gram48_run0 := by decide +kernel

private def box27702_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram48_run0.bind (run row27702Orientation.signs 30 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210))).map Grid.toRows)
private def box27702_12_gram48_run32 : Option (Grid 12) := box27702_12_gram48_run32Rows.map Grid.ofRows
private theorem box27702_12_gram48_run32_eq : (box27702_12_gram48_run0.bind (run row27702Orientation.signs 30 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210)) = box27702_12_gram48_run32 := by decide +kernel

private theorem box27702_12_gram48_run : box27702_12_gram34_right.bind (run row27702Orientation.signs 62 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210b26332b121303210b29632b12130321092b6b296b38632b121b063b992b6b296b38663b992b6b386b21086b9b09498b39143b031403143b963b8b386b04343b1) = box27702_12_gram48_run32 :=
  run_from_eq row27702Orientation.signs 32 30 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210b26332b121303210b29632b12130321092b6b296b38632b121b063b992b6b296b38663b992b6b386b21086b9b09498b39143b031403143b963b8b386b04343b1 box27702_12_gram48_run0_eq (box27702_12_gram48_run32_eq)

private def box27702_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram48_run32 0 0 1 11 (49744121774869) false).map Grid.toRows)
private def box27702_12_gram48_left : Option (Grid 12) := box27702_12_gram48_leftRows.map Grid.ofRows
private theorem box27702_12_gram48_left_eq : splitChild? row27702Orientation.signs box27702_12_gram48_run32 0 0 1 11 (49744121774869) false = box27702_12_gram48_left := by decide +kernel

private def box27702_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram48_run32 0 0 1 11 (49744121774869) true).map Grid.toRows)
private def box27702_12_gram48_right : Option (Grid 12) := box27702_12_gram48_rightRows.map Grid.ofRows
private theorem box27702_12_gram48_right_eq : splitChild? row27702Orientation.signs box27702_12_gram48_run32 0 0 1 11 (49744121774869) true = box27702_12_gram48_right := by decide +kernel

private def box27702_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram48_left.bind (run row27702Orientation.signs 3 0xb261b2312130))).map Grid.toRows)
private def box27702_12_gram49_run0 : Option (Grid 12) := box27702_12_gram49_run0Rows.map Grid.ofRows
private theorem box27702_12_gram49_run0_eq : (box27702_12_gram48_left.bind (run row27702Orientation.signs 3 0xb261b2312130)) = box27702_12_gram49_run0 := by decide +kernel

private theorem box27702_12_gram49_run : box27702_12_gram48_left.bind (run row27702Orientation.signs 3 0xb261b2312130) = box27702_12_gram49_run0 :=
  box27702_12_gram49_run0_eq

def box27702_12_gram49 : Tree 12 := .close 3 0xb261b2312130
private theorem box27702_12_gram49_checked : box27702_12_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram49_run (by decide +kernel)

private def box27702_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram48_right.bind (run row27702Orientation.signs 7 0xb162613232b1b261b23121303210))).map Grid.toRows)
private def box27702_12_gram50_run0 : Option (Grid 12) := box27702_12_gram50_run0Rows.map Grid.ofRows
private theorem box27702_12_gram50_run0_eq : (box27702_12_gram48_right.bind (run row27702Orientation.signs 7 0xb162613232b1b261b23121303210)) = box27702_12_gram50_run0 := by decide +kernel

private theorem box27702_12_gram50_run : box27702_12_gram48_right.bind (run row27702Orientation.signs 7 0xb162613232b1b261b23121303210) = box27702_12_gram50_run0 :=
  box27702_12_gram50_run0_eq

def box27702_12_gram50 : Tree 12 := .close 7 0xb162613232b1b261b23121303210
private theorem box27702_12_gram50_checked : box27702_12_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram50_run (by decide +kernel)

def box27702_12_gram48 : Tree 12 := .split 62 0x63b9619464b391b3913232b1b3212130321092b6b26332b1b231b32121303210b26332b1b23121303210b26332b12130321063b9b26332b121303210b26332b121303210b29632b12130321092b6b296b38632b121b063b992b6b296b38663b992b6b386b21086b9b09498b39143b031403143b963b8b386b04343b1 1 11 (49744121774869) box27702_12_gram49 box27702_12_gram50
private theorem box27702_12_gram48_checked : box27702_12_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram48_run box27702_12_gram48_left_eq box27702_12_gram48_right_eq box27702_12_gram49_checked box27702_12_gram50_checked

def box27702_12_gram34 : Tree 12 := .split 0 0x0 3 11 (-89529301071551) box27702_12_gram35 box27702_12_gram48
theorem box27702_12_gram34_checked : box27702_12_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram34_run box27702_12_gram34_left_eq box27702_12_gram34_right_eq box27702_12_gram35_checked box27702_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
