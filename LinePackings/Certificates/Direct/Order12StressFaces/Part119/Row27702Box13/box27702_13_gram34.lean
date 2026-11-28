module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_13_gram34_run : box27702_13_gram33_left.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram33_left :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram33_left

private def box27702_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram33_left 0 0 3 11 (-90201813583071) false).map Grid.toRows)
private def box27702_13_gram34_left : Option (Grid 12) := box27702_13_gram34_leftRows.map Grid.ofRows
private theorem box27702_13_gram34_left_eq : splitChild? row27702Orientation.signs box27702_13_gram33_left 0 0 3 11 (-90201813583071) false = box27702_13_gram34_left := by decide +kernel

private def box27702_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram33_left 0 0 3 11 (-90201813583071) true).map Grid.toRows)
private def box27702_13_gram34_right : Option (Grid 12) := box27702_13_gram34_rightRows.map Grid.ofRows
private theorem box27702_13_gram34_right_eq : splitChild? row27702Orientation.signs box27702_13_gram33_left 0 0 3 11 (-90201813583071) true = box27702_13_gram34_right := by decide +kernel

private theorem box27702_13_gram35_run : box27702_13_gram34_left.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram34_left :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram34_left

private def box27702_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram34_left 0 0 1 11 (47485396342531) false).map Grid.toRows)
private def box27702_13_gram35_left : Option (Grid 12) := box27702_13_gram35_leftRows.map Grid.ofRows
private theorem box27702_13_gram35_left_eq : splitChild? row27702Orientation.signs box27702_13_gram34_left 0 0 1 11 (47485396342531) false = box27702_13_gram35_left := by decide +kernel

private def box27702_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram34_left 0 0 1 11 (47485396342531) true).map Grid.toRows)
private def box27702_13_gram35_right : Option (Grid 12) := box27702_13_gram35_rightRows.map Grid.ofRows
private theorem box27702_13_gram35_right_eq : splitChild? row27702Orientation.signs box27702_13_gram34_left 0 0 1 11 (47485396342531) true = box27702_13_gram35_right := by decide +kernel

private def box27702_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram35_left.bind (run row27702Orientation.signs 4 0x21b0b031b04343b1))).map Grid.toRows)
private def box27702_13_gram36_run0 : Option (Grid 12) := box27702_13_gram36_run0Rows.map Grid.ofRows
private theorem box27702_13_gram36_run0_eq : (box27702_13_gram35_left.bind (run row27702Orientation.signs 4 0x21b0b031b04343b1)) = box27702_13_gram36_run0 := by decide +kernel

private theorem box27702_13_gram36_run : box27702_13_gram35_left.bind (run row27702Orientation.signs 4 0x21b0b031b04343b1) = box27702_13_gram36_run0 :=
  box27702_13_gram36_run0_eq

private def box27702_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram36_run0 0 0 3 11 (-109994842291822) false).map Grid.toRows)
private def box27702_13_gram36_left : Option (Grid 12) := box27702_13_gram36_leftRows.map Grid.ofRows
private theorem box27702_13_gram36_left_eq : splitChild? row27702Orientation.signs box27702_13_gram36_run0 0 0 3 11 (-109994842291822) false = box27702_13_gram36_left := by decide +kernel

private def box27702_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram36_run0 0 0 3 11 (-109994842291822) true).map Grid.toRows)
private def box27702_13_gram36_right : Option (Grid 12) := box27702_13_gram36_rightRows.map Grid.ofRows
private theorem box27702_13_gram36_right_eq : splitChild? row27702Orientation.signs box27702_13_gram36_run0 0 0 3 11 (-109994842291822) true = box27702_13_gram36_right := by decide +kernel

private def box27702_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram36_left.bind (run row27702Orientation.signs 32 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210b26381636132326121b032106132b26121b03210a6b5b26365b1b261326121b061b382a3b2613210619491b361b321b086b963b9a3b891b898b364b3ba53b031))).map Grid.toRows)
private def box27702_13_gram37_run0 : Option (Grid 12) := box27702_13_gram37_run0Rows.map Grid.ofRows
private theorem box27702_13_gram37_run0_eq : (box27702_13_gram36_left.bind (run row27702Orientation.signs 32 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210b26381636132326121b032106132b26121b03210a6b5b26365b1b261326121b061b382a3b2613210619491b361b321b086b963b9a3b891b898b364b3ba53b031)) = box27702_13_gram37_run0 := by decide +kernel

private def box27702_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram37_run0.bind (run row27702Orientation.signs 32 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210))).map Grid.toRows)
private def box27702_13_gram37_run32 : Option (Grid 12) := box27702_13_gram37_run32Rows.map Grid.ofRows
private theorem box27702_13_gram37_run32_eq : (box27702_13_gram37_run0.bind (run row27702Orientation.signs 32 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210)) = box27702_13_gram37_run32 := by decide +kernel

private def box27702_13_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram37_run32.bind (run row27702Orientation.signs 6 0xa4b88163613286b184b132b1))).map Grid.toRows)
private def box27702_13_gram37_run64 : Option (Grid 12) := box27702_13_gram37_run64Rows.map Grid.ofRows
private theorem box27702_13_gram37_run64_eq : (box27702_13_gram37_run32.bind (run row27702Orientation.signs 6 0xa4b88163613286b184b132b1)) = box27702_13_gram37_run64 := by decide +kernel

private theorem box27702_13_gram37_run : box27702_13_gram36_left.bind (run row27702Orientation.signs 70 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210b26381636132326121b032106132b26121b03210a6b5b26365b1b261326121b061b382a3b2613210619491b361b321b086b963b9a3b891b898b364b3ba53b031) = box27702_13_gram37_run64 :=
  run_from_eq row27702Orientation.signs 32 38 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210b26381636132326121b032106132b26121b03210a6b5b26365b1b261326121b061b382a3b2613210619491b361b321b086b963b9a3b891b898b364b3ba53b031 box27702_13_gram37_run0_eq (run_from_eq row27702Orientation.signs 32 6 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210 box27702_13_gram37_run32_eq (box27702_13_gram37_run64_eq))

private def box27702_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram37_run64 0 0 1 11 (37583844222429) false).map Grid.toRows)
private def box27702_13_gram37_left : Option (Grid 12) := box27702_13_gram37_leftRows.map Grid.ofRows
private theorem box27702_13_gram37_left_eq : splitChild? row27702Orientation.signs box27702_13_gram37_run64 0 0 1 11 (37583844222429) false = box27702_13_gram37_left := by decide +kernel

private def box27702_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram37_run64 0 0 1 11 (37583844222429) true).map Grid.toRows)
private def box27702_13_gram37_right : Option (Grid 12) := box27702_13_gram37_rightRows.map Grid.ofRows
private theorem box27702_13_gram37_right_eq : splitChild? row27702Orientation.signs box27702_13_gram37_run64 0 0 1 11 (37583844222429) true = box27702_13_gram37_right := by decide +kernel

private def box27702_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram37_left.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b742764286b165b184b182b142b132b16481b2616431b3212130b720321042a7a4b361b3a2838163708286b143b182b132b1))).map Grid.toRows)
private def box27702_13_gram38_run0 : Option (Grid 12) := box27702_13_gram38_run0Rows.map Grid.ofRows
private theorem box27702_13_gram38_run0_eq : (box27702_13_gram37_left.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b742764286b165b184b182b142b132b16481b2616431b3212130b720321042a7a4b361b3a2838163708286b143b182b132b1)) = box27702_13_gram38_run0 := by decide +kernel

private theorem box27702_13_gram38_run : box27702_13_gram37_left.bind (run row27702Orientation.signs 32 0x42a7a486a283a673a65373b27382b742764286b165b184b182b142b132b16481b2616431b3212130b720321042a7a4b361b3a2838163708286b143b182b132b1) = box27702_13_gram38_run0 :=
  box27702_13_gram38_run0_eq

def box27702_13_gram38 : Tree 12 := .close 32 0x42a7a486a283a673a65373b27382b742764286b165b184b182b142b132b16481b2616431b3212130b720321042a7a4b361b3a2838163708286b143b182b132b1
private theorem box27702_13_gram38_checked : box27702_13_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram38_run (by decide +kernel)

private def box27702_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram37_right.bind (run row27702Orientation.signs 32 0x94329241324143212130321042a792b6a274a253a47252b142b132b1b261532121303210a4b842a7a2635263a653613265b184b143b152b132b1b26121303210))).map Grid.toRows)
private def box27702_13_gram39_run0 : Option (Grid 12) := box27702_13_gram39_run0Rows.map Grid.ofRows
private theorem box27702_13_gram39_run0_eq : (box27702_13_gram37_right.bind (run row27702Orientation.signs 32 0x94329241324143212130321042a792b6a274a253a47252b142b132b1b261532121303210a4b842a7a2635263a653613265b184b143b152b132b1b26121303210)) = box27702_13_gram39_run0 := by decide +kernel

private theorem box27702_13_gram39_run : box27702_13_gram37_right.bind (run row27702Orientation.signs 32 0x94329241324143212130321042a792b6a274a253a47252b142b132b1b261532121303210a4b842a7a2635263a653613265b184b143b152b132b1b26121303210) = box27702_13_gram39_run0 :=
  box27702_13_gram39_run0_eq

def box27702_13_gram39 : Tree 12 := .close 32 0x94329241324143212130321042a792b6a274a253a47252b142b132b1b261532121303210a4b842a7a2635263a653613265b184b143b152b132b1b26121303210
private theorem box27702_13_gram39_checked : box27702_13_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram39_run (by decide +kernel)

def box27702_13_gram37 : Tree 12 := .split 70 0xa4b88163613286b184b132b1b261213032108163613286b132b1b26121303210a2838163613232b1b261826121303210613232b1b26121303210613286b13261213032106132326121b03210b26381636132326121b032106132b26121b03210a6b5b26365b1b261326121b061b382a3b2613210619491b361b321b086b963b9a3b891b898b364b3ba53b031 1 11 (37583844222429) box27702_13_gram38 box27702_13_gram39
private theorem box27702_13_gram37_checked : box27702_13_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram37_run box27702_13_gram37_left_eq box27702_13_gram37_right_eq box27702_13_gram38_checked box27702_13_gram39_checked

private def box27702_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram36_right.bind (run row27702Orientation.signs 23 0xb16261322130321032b992b6b263216332612130321032b661b3b26121b0b21063b9619464b391b3914343b1b031))).map Grid.toRows)
private def box27702_13_gram40_run0 : Option (Grid 12) := box27702_13_gram40_run0Rows.map Grid.ofRows
private theorem box27702_13_gram40_run0_eq : (box27702_13_gram36_right.bind (run row27702Orientation.signs 23 0xb16261322130321032b992b6b263216332612130321032b661b3b26121b0b21063b9619464b391b3914343b1b031)) = box27702_13_gram40_run0 := by decide +kernel

private theorem box27702_13_gram40_run : box27702_13_gram36_right.bind (run row27702Orientation.signs 23 0xb16261322130321032b992b6b263216332612130321032b661b3b26121b0b21063b9619464b391b3914343b1b031) = box27702_13_gram40_run0 :=
  box27702_13_gram40_run0_eq

def box27702_13_gram40 : Tree 12 := .close 23 0xb16261322130321032b992b6b263216332612130321032b661b3b26121b0b21063b9619464b391b3914343b1b031
private theorem box27702_13_gram40_checked : box27702_13_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram40_run (by decide +kernel)

def box27702_13_gram36 : Tree 12 := .split 4 0x21b0b031b04343b1 3 11 (-109994842291822) box27702_13_gram37 box27702_13_gram40
private theorem box27702_13_gram36_checked : box27702_13_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram36_run box27702_13_gram36_left_eq box27702_13_gram36_right_eq box27702_13_gram37_checked box27702_13_gram40_checked

private def box27702_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram35_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_13_gram41_run0 : Option (Grid 12) := box27702_13_gram41_run0Rows.map Grid.ofRows
private theorem box27702_13_gram41_run0_eq : (box27702_13_gram35_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_13_gram41_run0 := by decide +kernel

private theorem box27702_13_gram41_run : box27702_13_gram35_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_13_gram41_run0 :=
  box27702_13_gram41_run0_eq

private def box27702_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram41_run0 0 0 3 11 (-109994842291822) false).map Grid.toRows)
private def box27702_13_gram41_left : Option (Grid 12) := box27702_13_gram41_leftRows.map Grid.ofRows
private theorem box27702_13_gram41_left_eq : splitChild? row27702Orientation.signs box27702_13_gram41_run0 0 0 3 11 (-109994842291822) false = box27702_13_gram41_left := by decide +kernel

private def box27702_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram41_run0 0 0 3 11 (-109994842291822) true).map Grid.toRows)
private def box27702_13_gram41_right : Option (Grid 12) := box27702_13_gram41_rightRows.map Grid.ofRows
private theorem box27702_13_gram41_right_eq : splitChild? row27702Orientation.signs box27702_13_gram41_run0 0 0 3 11 (-109994842291822) true = box27702_13_gram41_right := by decide +kernel

private def box27702_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram41_left.bind (run row27702Orientation.signs 6 0x61b386b963b9a3b898b3ba53))).map Grid.toRows)
private def box27702_13_gram42_run0 : Option (Grid 12) := box27702_13_gram42_run0Rows.map Grid.ofRows
private theorem box27702_13_gram42_run0_eq : (box27702_13_gram41_left.bind (run row27702Orientation.signs 6 0x61b386b963b9a3b898b3ba53)) = box27702_13_gram42_run0 := by decide +kernel

private theorem box27702_13_gram42_run : box27702_13_gram41_left.bind (run row27702Orientation.signs 6 0x61b386b963b9a3b898b3ba53) = box27702_13_gram42_run0 :=
  box27702_13_gram42_run0_eq

private def box27702_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram42_run0 0 0 1 11 (57386948462633) false).map Grid.toRows)
private def box27702_13_gram42_left : Option (Grid 12) := box27702_13_gram42_leftRows.map Grid.ofRows
private theorem box27702_13_gram42_left_eq : splitChild? row27702Orientation.signs box27702_13_gram42_run0 0 0 1 11 (57386948462633) false = box27702_13_gram42_left := by decide +kernel

private def box27702_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram42_run0 0 0 1 11 (57386948462633) true).map Grid.toRows)
private def box27702_13_gram42_right : Option (Grid 12) := box27702_13_gram42_rightRows.map Grid.ofRows
private theorem box27702_13_gram42_right_eq : splitChild? row27702Orientation.signs box27702_13_gram42_run0 0 0 1 11 (57386948462633) true = box27702_13_gram42_right := by decide +kernel

private def box27702_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram42_left.bind (run row27702Orientation.signs 32 0xb24121b0b24042a7a25352b1b261532121b03210a4b8ba8585b152b1b261326152b021b08563816365b1b26121b061b36193b263b261321061b991b3403121b091b881b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_13_gram43_run0 : Option (Grid 12) := box27702_13_gram43_run0Rows.map Grid.ofRows
private theorem box27702_13_gram43_run0_eq : (box27702_13_gram42_left.bind (run row27702Orientation.signs 32 0xb24121b0b24042a7a25352b1b261532121b03210a4b8ba8585b152b1b261326152b021b08563816365b1b26121b061b36193b263b261321061b991b3403121b091b881b3849384b143b150b1b031)) = box27702_13_gram43_run0 := by decide +kernel

private def box27702_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram43_run0.bind (run row27702Orientation.signs 7 0xb24121b0b24042a7a25352b1b261))).map Grid.toRows)
private def box27702_13_gram43_run32 : Option (Grid 12) := box27702_13_gram43_run32Rows.map Grid.ofRows
private theorem box27702_13_gram43_run32_eq : (box27702_13_gram43_run0.bind (run row27702Orientation.signs 7 0xb24121b0b24042a7a25352b1b261)) = box27702_13_gram43_run32 := by decide +kernel

private theorem box27702_13_gram43_run : box27702_13_gram42_left.bind (run row27702Orientation.signs 39 0xb24121b0b24042a7a25352b1b261532121b03210a4b8ba8585b152b1b261326152b021b08563816365b1b26121b061b36193b263b261321061b991b3403121b091b881b3849384b143b150b1b031) = box27702_13_gram43_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xb24121b0b24042a7a25352b1b261532121b03210a4b8ba8585b152b1b261326152b021b08563816365b1b26121b061b36193b263b261321061b991b3403121b091b881b3849384b143b150b1b031 box27702_13_gram43_run0_eq (box27702_13_gram43_run32_eq)

def box27702_13_gram43 : Tree 12 := .close 39 0xb24121b0b24042a7a25352b1b261532121b03210a4b8ba8585b152b1b261326152b021b08563816365b1b26121b061b36193b263b261321061b991b3403121b091b881b3849384b143b150b1b031
private theorem box27702_13_gram43_checked : box27702_13_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram43_run (by decide +kernel)

private def box27702_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram42_right.bind (run row27702Orientation.signs 2 0x84b1b041))).map Grid.toRows)
private def box27702_13_gram44_run0 : Option (Grid 12) := box27702_13_gram44_run0Rows.map Grid.ofRows
private theorem box27702_13_gram44_run0_eq : (box27702_13_gram42_right.bind (run row27702Orientation.signs 2 0x84b1b041)) = box27702_13_gram44_run0 := by decide +kernel

private theorem box27702_13_gram44_run : box27702_13_gram42_right.bind (run row27702Orientation.signs 2 0x84b1b041) = box27702_13_gram44_run0 :=
  box27702_13_gram44_run0_eq

private def box27702_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram44_run0 0 0 3 11 (-119891356646197) false).map Grid.toRows)
private def box27702_13_gram44_left : Option (Grid 12) := box27702_13_gram44_leftRows.map Grid.ofRows
private theorem box27702_13_gram44_left_eq : splitChild? row27702Orientation.signs box27702_13_gram44_run0 0 0 3 11 (-119891356646197) false = box27702_13_gram44_left := by decide +kernel

private def box27702_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram44_run0 0 0 3 11 (-119891356646197) true).map Grid.toRows)
private def box27702_13_gram44_right : Option (Grid 12) := box27702_13_gram44_rightRows.map Grid.ofRows
private theorem box27702_13_gram44_right_eq : splitChild? row27702Orientation.signs box27702_13_gram44_run0 0 0 3 11 (-119891356646197) true = box27702_13_gram44_right := by decide +kernel

private def box27702_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram44_left.bind (run row27702Orientation.signs 32 0xb42042a7a25352b121b0b26352633210b26152b021b0b26121b0a4b861b565b3ba53b261534121b054b1b261b49061b3849361839083403121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031))).map Grid.toRows)
private def box27702_13_gram45_run0 : Option (Grid 12) := box27702_13_gram45_run0Rows.map Grid.ofRows
private theorem box27702_13_gram45_run0_eq : (box27702_13_gram44_left.bind (run row27702Orientation.signs 32 0xb42042a7a25352b121b0b26352633210b26152b021b0b26121b0a4b861b565b3ba53b261534121b054b1b261b49061b3849361839083403121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031)) = box27702_13_gram45_run0 := by decide +kernel

private def box27702_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram45_run0.bind (run row27702Orientation.signs 10 0xb42042a7a25352b121b0b26352633210b26152b0))).map Grid.toRows)
private def box27702_13_gram45_run32 : Option (Grid 12) := box27702_13_gram45_run32Rows.map Grid.ofRows
private theorem box27702_13_gram45_run32_eq : (box27702_13_gram45_run0.bind (run row27702Orientation.signs 10 0xb42042a7a25352b121b0b26352633210b26152b0)) = box27702_13_gram45_run32 := by decide +kernel

private theorem box27702_13_gram45_run : box27702_13_gram44_left.bind (run row27702Orientation.signs 42 0xb42042a7a25352b121b0b26352633210b26152b021b0b26121b0a4b861b565b3ba53b261534121b054b1b261b49061b3849361839083403121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031) = box27702_13_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xb42042a7a25352b121b0b26352633210b26152b021b0b26121b0a4b861b565b3ba53b261534121b054b1b261b49061b3849361839083403121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031 box27702_13_gram45_run0_eq (box27702_13_gram45_run32_eq)

def box27702_13_gram45 : Tree 12 := .close 42 0xb42042a7a25352b121b0b26352633210b26152b021b0b26121b0a4b861b565b3ba53b261534121b054b1b261b49061b3849361839083403121b0549086b963b9a3b898b381b380b39083ba5343b180b150b1b031
private theorem box27702_13_gram45_checked : box27702_13_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram45_run (by decide +kernel)

private def box27702_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram44_right.bind (run row27702Orientation.signs 32 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0321042a7a25354b152b1b261326152b021b0b49054903210a4b861b384936183908380b1b261403121b0531086b9618498b364b381b361b3849343b150b1b031))).map Grid.toRows)
private def box27702_13_gram46_run0 : Option (Grid 12) := box27702_13_gram46_run0Rows.map Grid.ofRows
private theorem box27702_13_gram46_run0_eq : (box27702_13_gram44_right.bind (run row27702Orientation.signs 32 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0321042a7a25354b152b1b261326152b021b0b49054903210a4b861b384936183908380b1b261403121b0531086b9618498b364b381b361b3849343b150b1b031)) = box27702_13_gram46_run0 := by decide +kernel

private def box27702_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram46_run0.bind (run row27702Orientation.signs 12 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0))).map Grid.toRows)
private def box27702_13_gram46_run32 : Option (Grid 12) := box27702_13_gram46_run32Rows.map Grid.ofRows
private theorem box27702_13_gram46_run32_eq : (box27702_13_gram46_run0.bind (run row27702Orientation.signs 12 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0)) = box27702_13_gram46_run32 := by decide +kernel

private theorem box27702_13_gram46_run : box27702_13_gram44_right.bind (run row27702Orientation.signs 44 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0321042a7a25354b152b1b261326152b021b0b49054903210a4b861b384936183908380b1b261403121b0531086b9618498b364b381b361b3849343b150b1b031) = box27702_13_gram46_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0321042a7a25354b152b1b261326152b021b0b49054903210a4b861b384936183908380b1b261403121b0531086b9618498b364b381b361b3849343b150b1b031 box27702_13_gram46_run0_eq (box27702_13_gram46_run32_eq)

def box27702_13_gram46 : Tree 12 := .close 44 0x32a5a274a4b3ba53a253a47253b152b142b1b261534121b0321042a7a25354b152b1b261326152b021b0b49054903210a4b861b384936183908380b1b261403121b0531086b9618498b364b381b361b3849343b150b1b031
private theorem box27702_13_gram46_checked : box27702_13_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram46_run (by decide +kernel)

def box27702_13_gram44 : Tree 12 := .split 2 0x84b1b041 3 11 (-119891356646197) box27702_13_gram45 box27702_13_gram46
private theorem box27702_13_gram44_checked : box27702_13_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram44_run box27702_13_gram44_left_eq box27702_13_gram44_right_eq box27702_13_gram45_checked box27702_13_gram46_checked

def box27702_13_gram42 : Tree 12 := .split 6 0x61b386b963b9a3b898b3ba53 1 11 (57386948462633) box27702_13_gram43 box27702_13_gram44
private theorem box27702_13_gram42_checked : box27702_13_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram42_run box27702_13_gram42_left_eq box27702_13_gram42_right_eq box27702_13_gram43_checked box27702_13_gram44_checked

private def box27702_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram41_right.bind (run row27702Orientation.signs 32 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b132612130321061323261213032108563613265b184b1326121303210816361323261213032105263326152b021b0b263826365b1b261326165b361b36193321086b391b321b063b991b898b381b350b1b031))).map Grid.toRows)
private def box27702_13_gram47_run0 : Option (Grid 12) := box27702_13_gram47_run0Rows.map Grid.ofRows
private theorem box27702_13_gram47_run0_eq : (box27702_13_gram41_right.bind (run row27702Orientation.signs 32 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b132612130321061323261213032108563613265b184b1326121303210816361323261213032105263326152b021b0b263826365b1b261326165b361b36193321086b391b321b063b991b898b381b350b1b031)) = box27702_13_gram47_run0 := by decide +kernel

private def box27702_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram47_run0.bind (run row27702Orientation.signs 32 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b1326121303210613232612130321085636132))).map Grid.toRows)
private def box27702_13_gram47_run32 : Option (Grid 12) := box27702_13_gram47_run32Rows.map Grid.ofRows
private theorem box27702_13_gram47_run32_eq : (box27702_13_gram47_run0.bind (run row27702Orientation.signs 32 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b1326121303210613232612130321085636132)) = box27702_13_gram47_run32 := by decide +kernel

private theorem box27702_13_gram47_run : box27702_13_gram41_right.bind (run row27702Orientation.signs 64 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b132612130321061323261213032108563613265b184b1326121303210816361323261213032105263326152b021b0b263826365b1b261326165b361b36193321086b391b321b063b991b898b381b350b1b031) = box27702_13_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 32 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b132612130321061323261213032108563613265b184b1326121303210816361323261213032105263326152b021b0b263826365b1b261326165b361b36193321086b391b321b063b991b898b381b350b1b031 box27702_13_gram47_run0_eq (box27702_13_gram47_run32_eq)

private def box27702_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram47_run32 0 0 1 11 (57386948462633) false).map Grid.toRows)
private def box27702_13_gram47_left : Option (Grid 12) := box27702_13_gram47_leftRows.map Grid.ofRows
private theorem box27702_13_gram47_left_eq : splitChild? row27702Orientation.signs box27702_13_gram47_run32 0 0 1 11 (57386948462633) false = box27702_13_gram47_left := by decide +kernel

private def box27702_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram47_run32 0 0 1 11 (57386948462633) true).map Grid.toRows)
private def box27702_13_gram47_right : Option (Grid 12) := box27702_13_gram47_rightRows.map Grid.ofRows
private theorem box27702_13_gram47_right_eq : splitChild? row27702Orientation.signs box27702_13_gram47_run32 0 0 1 11 (57386948462633) true = box27702_13_gram47_right := by decide +kernel

private def box27702_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram47_left.bind (run row27702Orientation.signs 23 0x924042a7a2b5ba85a4b392b39083ba53803285b153b143b182b152b142b132b140b1b261b231b031b32121303210))).map Grid.toRows)
private def box27702_13_gram48_run0 : Option (Grid 12) := box27702_13_gram48_run0Rows.map Grid.ofRows
private theorem box27702_13_gram48_run0_eq : (box27702_13_gram47_left.bind (run row27702Orientation.signs 23 0x924042a7a2b5ba85a4b392b39083ba53803285b153b143b182b152b142b132b140b1b261b231b031b32121303210)) = box27702_13_gram48_run0 := by decide +kernel

private theorem box27702_13_gram48_run : box27702_13_gram47_left.bind (run row27702Orientation.signs 23 0x924042a7a2b5ba85a4b392b39083ba53803285b153b143b182b152b142b132b140b1b261b231b031b32121303210) = box27702_13_gram48_run0 :=
  box27702_13_gram48_run0_eq

def box27702_13_gram48 : Tree 12 := .close 23 0x924042a7a2b5ba85a4b392b39083ba53803285b153b143b182b152b142b132b140b1b261b231b031b32121303210
private theorem box27702_13_gram48_checked : box27702_13_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram48_run (by decide +kernel)

private def box27702_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram47_right.bind (run row27702Orientation.signs 18 0x32a5a274a47253b152b142b132b1b261b3212130a4b842a7a2b5ba8585b184b152b132b1))).map Grid.toRows)
private def box27702_13_gram49_run0 : Option (Grid 12) := box27702_13_gram49_run0Rows.map Grid.ofRows
private theorem box27702_13_gram49_run0_eq : (box27702_13_gram47_right.bind (run row27702Orientation.signs 18 0x32a5a274a47253b152b142b132b1b261b3212130a4b842a7a2b5ba8585b184b152b132b1)) = box27702_13_gram49_run0 := by decide +kernel

private theorem box27702_13_gram49_run : box27702_13_gram47_right.bind (run row27702Orientation.signs 18 0x32a5a274a47253b152b142b132b1b261b3212130a4b842a7a2b5ba8585b184b152b132b1) = box27702_13_gram49_run0 :=
  box27702_13_gram49_run0_eq

def box27702_13_gram49 : Tree 12 := .close 18 0x32a5a274a47253b152b142b132b1b261b3212130a4b842a7a2b5ba8585b184b152b132b1
private theorem box27702_13_gram49_checked : box27702_13_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram49_run (by decide +kernel)

def box27702_13_gram47 : Tree 12 := .split 64 0xa4b8a3b88163ba53613286b1b2613261b32121303210ba856132b2613261213032106132326121303210613285b132612130321061323261213032108563613265b184b1326121303210816361323261213032105263326152b021b0b263826365b1b261326165b361b36193321086b391b321b063b991b898b381b350b1b031 1 11 (57386948462633) box27702_13_gram48 box27702_13_gram49
private theorem box27702_13_gram47_checked : box27702_13_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram47_run box27702_13_gram47_left_eq box27702_13_gram47_right_eq box27702_13_gram48_checked box27702_13_gram49_checked

def box27702_13_gram41 : Tree 12 := .split 1 0xb041 3 11 (-109994842291822) box27702_13_gram42 box27702_13_gram47
private theorem box27702_13_gram41_checked : box27702_13_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram41_run box27702_13_gram41_left_eq box27702_13_gram41_right_eq box27702_13_gram42_checked box27702_13_gram47_checked

def box27702_13_gram35 : Tree 12 := .split 0 0x0 1 11 (47485396342531) box27702_13_gram36 box27702_13_gram41
private theorem box27702_13_gram35_checked : box27702_13_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram35_run box27702_13_gram35_left_eq box27702_13_gram35_right_eq box27702_13_gram36_checked box27702_13_gram41_checked

private def box27702_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram34_right.bind (run row27702Orientation.signs 25 0x63b9b296b3866184849332b121b086b963b992b6b29698b364b392b6b296b38692b6b210b094b031403143b963b8b04343b1))).map Grid.toRows)
private def box27702_13_gram50_run0 : Option (Grid 12) := box27702_13_gram50_run0Rows.map Grid.ofRows
private theorem box27702_13_gram50_run0_eq : (box27702_13_gram34_right.bind (run row27702Orientation.signs 25 0x63b9b296b3866184849332b121b086b963b992b6b29698b364b392b6b296b38692b6b210b094b031403143b963b8b04343b1)) = box27702_13_gram50_run0 := by decide +kernel

private theorem box27702_13_gram50_run : box27702_13_gram34_right.bind (run row27702Orientation.signs 25 0x63b9b296b3866184849332b121b086b963b992b6b29698b364b392b6b296b38692b6b210b094b031403143b963b8b04343b1) = box27702_13_gram50_run0 :=
  box27702_13_gram50_run0_eq

private def box27702_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram50_run0 0 0 1 11 (47485396342531) false).map Grid.toRows)
private def box27702_13_gram50_left : Option (Grid 12) := box27702_13_gram50_leftRows.map Grid.ofRows
private theorem box27702_13_gram50_left_eq : splitChild? row27702Orientation.signs box27702_13_gram50_run0 0 0 1 11 (47485396342531) false = box27702_13_gram50_left := by decide +kernel

private def box27702_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram50_run0 0 0 1 11 (47485396342531) true).map Grid.toRows)
private def box27702_13_gram50_right : Option (Grid 12) := box27702_13_gram50_rightRows.map Grid.ofRows
private theorem box27702_13_gram50_right_eq : splitChild? row27702Orientation.signs box27702_13_gram50_run0 0 0 1 11 (47485396342531) true = box27702_13_gram50_right := by decide +kernel

private def box27702_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram50_left.bind (run row27702Orientation.signs 14 0x312032b6b2612130b21063b96194914343b132b1b341b03121303210))).map Grid.toRows)
private def box27702_13_gram51_run0 : Option (Grid 12) := box27702_13_gram51_run0Rows.map Grid.ofRows
private theorem box27702_13_gram51_run0_eq : (box27702_13_gram50_left.bind (run row27702Orientation.signs 14 0x312032b6b2612130b21063b96194914343b132b1b341b03121303210)) = box27702_13_gram51_run0 := by decide +kernel

private theorem box27702_13_gram51_run : box27702_13_gram50_left.bind (run row27702Orientation.signs 14 0x312032b6b2612130b21063b96194914343b132b1b341b03121303210) = box27702_13_gram51_run0 :=
  box27702_13_gram51_run0_eq

def box27702_13_gram51 : Tree 12 := .close 14 0x312032b6b2612130b21063b96194914343b132b1b341b03121303210
private theorem box27702_13_gram51_checked : box27702_13_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram51_run (by decide +kernel)

private def box27702_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram50_right.bind (run row27702Orientation.signs 32 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386b26386b132b12130321063b932b6b296b38661b3816386b12130321063b961b892b632b6b386816386b12130b210321063b961b8b38661b332b1b03121303210))).map Grid.toRows)
private def box27702_13_gram52_run0 : Option (Grid 12) := box27702_13_gram52_run0Rows.map Grid.ofRows
private theorem box27702_13_gram52_run0_eq : (box27702_13_gram50_right.bind (run row27702Orientation.signs 32 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386b26386b132b12130321063b932b6b296b38661b3816386b12130321063b961b892b632b6b386816386b12130b210321063b961b8b38661b332b1b03121303210)) = box27702_13_gram52_run0 := by decide +kernel

private def box27702_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram52_run0.bind (run row27702Orientation.signs 31 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386))).map Grid.toRows)
private def box27702_13_gram52_run32 : Option (Grid 12) := box27702_13_gram52_run32Rows.map Grid.ofRows
private theorem box27702_13_gram52_run32_eq : (box27702_13_gram52_run0.bind (run row27702Orientation.signs 31 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386)) = box27702_13_gram52_run32 := by decide +kernel

private theorem box27702_13_gram52_run : box27702_13_gram50_right.bind (run row27702Orientation.signs 63 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386b26386b132b12130321063b932b6b296b38661b3816386b12130321063b961b892b632b6b386816386b12130b210321063b961b8b38661b332b1b03121303210) = box27702_13_gram52_run32 :=
  run_from_eq row27702Orientation.signs 32 31 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386b26386b132b12130321063b932b6b296b38661b3816386b12130321063b961b892b632b6b386816386b12130b210321063b961b8b38661b332b1b03121303210 box27702_13_gram52_run0_eq (box27702_13_gram52_run32_eq)

def box27702_13_gram52 : Tree 12 := .close 63 0xb162613232b1b261b2312130321063b9613232b1b261b231b3212130321063b9b263613232b1b3212130321063b9b386b26332b12130321063b932b6b386b26386b132b12130321063b932b6b296b38661b3816386b12130321063b961b892b632b6b386816386b12130b210321063b961b8b38661b332b1b03121303210
private theorem box27702_13_gram52_checked : box27702_13_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram52_run (by decide +kernel)

def box27702_13_gram50 : Tree 12 := .split 25 0x63b9b296b3866184849332b121b086b963b992b6b29698b364b392b6b296b38692b6b210b094b031403143b963b8b04343b1 1 11 (47485396342531) box27702_13_gram51 box27702_13_gram52
private theorem box27702_13_gram50_checked : box27702_13_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram50_run box27702_13_gram50_left_eq box27702_13_gram50_right_eq box27702_13_gram51_checked box27702_13_gram52_checked

def box27702_13_gram34 : Tree 12 := .split 0 0x0 3 11 (-90201813583071) box27702_13_gram35 box27702_13_gram50
theorem box27702_13_gram34_checked : box27702_13_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram34_run box27702_13_gram34_left_eq box27702_13_gram34_right_eq box27702_13_gram35_checked box27702_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
