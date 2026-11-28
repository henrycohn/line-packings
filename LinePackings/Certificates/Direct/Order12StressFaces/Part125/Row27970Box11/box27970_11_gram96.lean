module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram80_right.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box27970_11_gram96_run0 : Option (Grid 12) := box27970_11_gram96_run0Rows.map Grid.ofRows
private theorem box27970_11_gram96_run0_eq : (box27970_11_gram80_right.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_11_gram96_run0 := by decide +kernel

private theorem box27970_11_gram96_run : box27970_11_gram80_right.bind (run row27970Orientation.signs 1 0x43b8) = box27970_11_gram96_run0 :=
  box27970_11_gram96_run0_eq

private def box27970_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram96_run0 0 0 1 11 (91592069920696) false).map Grid.toRows)
private def box27970_11_gram96_left : Option (Grid 12) := box27970_11_gram96_leftRows.map Grid.ofRows
private theorem box27970_11_gram96_left_eq : splitChild? row27970Orientation.signs box27970_11_gram96_run0 0 0 1 11 (91592069920696) false = box27970_11_gram96_left := by decide +kernel

private def box27970_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram96_run0 0 0 1 11 (91592069920696) true).map Grid.toRows)
private def box27970_11_gram96_right : Option (Grid 12) := box27970_11_gram96_rightRows.map Grid.ofRows
private theorem box27970_11_gram96_right_eq : splitChild? row27970Orientation.signs box27970_11_gram96_run0 0 0 1 11 (91592069920696) true = box27970_11_gram96_right := by decide +kernel

private def box27970_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram96_left.bind (run row27970Orientation.signs 15 0x321021b075b4b27442b1b78171b4b274b78171b4b031b04343b1b781b451))).map Grid.toRows)
private def box27970_11_gram97_run0 : Option (Grid 12) := box27970_11_gram97_run0Rows.map Grid.ofRows
private theorem box27970_11_gram97_run0_eq : (box27970_11_gram96_left.bind (run row27970Orientation.signs 15 0x321021b075b4b27442b1b78171b4b274b78171b4b031b04343b1b781b451)) = box27970_11_gram97_run0 := by decide +kernel

private theorem box27970_11_gram97_run : box27970_11_gram96_left.bind (run row27970Orientation.signs 15 0x321021b075b4b27442b1b78171b4b274b78171b4b031b04343b1b781b451) = box27970_11_gram97_run0 :=
  box27970_11_gram97_run0_eq

private def box27970_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram97_run0 0 0 3 11 (-82597577785289) false).map Grid.toRows)
private def box27970_11_gram97_left : Option (Grid 12) := box27970_11_gram97_leftRows.map Grid.ofRows
private theorem box27970_11_gram97_left_eq : splitChild? row27970Orientation.signs box27970_11_gram97_run0 0 0 3 11 (-82597577785289) false = box27970_11_gram97_left := by decide +kernel

private def box27970_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram97_run0 0 0 3 11 (-82597577785289) true).map Grid.toRows)
private def box27970_11_gram97_right : Option (Grid 12) := box27970_11_gram97_rightRows.map Grid.ofRows
private theorem box27970_11_gram97_right_eq : splitChild? row27970Orientation.signs box27970_11_gram97_run0 0 0 3 11 (-82597577785289) true = box27970_11_gram97_right := by decide +kernel

private def box27970_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram97_left.bind (run row27970Orientation.signs 6 0x321021b0a39595b353b1b031))).map Grid.toRows)
private def box27970_11_gram98_run0 : Option (Grid 12) := box27970_11_gram98_run0Rows.map Grid.ofRows
private theorem box27970_11_gram98_run0_eq : (box27970_11_gram97_left.bind (run row27970Orientation.signs 6 0x321021b0a39595b353b1b031)) = box27970_11_gram98_run0 := by decide +kernel

private theorem box27970_11_gram98_run : box27970_11_gram97_left.bind (run row27970Orientation.signs 6 0x321021b0a39595b353b1b031) = box27970_11_gram98_run0 :=
  box27970_11_gram98_run0_eq

private def box27970_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram98_run0 0 0 1 11 (80576053334763) false).map Grid.toRows)
private def box27970_11_gram98_left : Option (Grid 12) := box27970_11_gram98_leftRows.map Grid.ofRows
private theorem box27970_11_gram98_left_eq : splitChild? row27970Orientation.signs box27970_11_gram98_run0 0 0 1 11 (80576053334763) false = box27970_11_gram98_left := by decide +kernel

private def box27970_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram98_run0 0 0 1 11 (80576053334763) true).map Grid.toRows)
private def box27970_11_gram98_right : Option (Grid 12) := box27970_11_gram98_rightRows.map Grid.ofRows
private theorem box27970_11_gram98_right_eq : splitChild? row27970Orientation.signs box27970_11_gram98_run0 0 0 1 11 (80576053334763) true = box27970_11_gram98_right := by decide +kernel

private def box27970_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram98_left.bind (run row27970Orientation.signs 21 0xa2b6a253ba4352b1b281827152b021b0a3b9b2a681b3a253ba4353b143b152b150b15271b451b03121b0))).map Grid.toRows)
private def box27970_11_gram99_run0 : Option (Grid 12) := box27970_11_gram99_run0Rows.map Grid.ofRows
private theorem box27970_11_gram99_run0_eq : (box27970_11_gram98_left.bind (run row27970Orientation.signs 21 0xa2b6a253ba4352b1b281827152b021b0a3b9b2a681b3a253ba4353b143b152b150b15271b451b03121b0)) = box27970_11_gram99_run0 := by decide +kernel

private theorem box27970_11_gram99_run : box27970_11_gram98_left.bind (run row27970Orientation.signs 21 0xa2b6a253ba4352b1b281827152b021b0a3b9b2a681b3a253ba4353b143b152b150b15271b451b03121b0) = box27970_11_gram99_run0 :=
  box27970_11_gram99_run0_eq

def box27970_11_gram99 : Tree 12 := .close 21 0xa2b6a253ba4352b1b281827152b021b0a3b9b2a681b3a253ba4353b143b152b150b15271b451b03121b0
private theorem box27970_11_gram99_checked : box27970_11_gram99.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram99_run (by decide +kernel)

private def box27970_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram98_right.bind (run row27970Orientation.signs 19 0x21b66182b281827161b021b0b2a6a25352b0a3b961b881b3ba4353b143b152b150b1b451b031))).map Grid.toRows)
private def box27970_11_gram100_run0 : Option (Grid 12) := box27970_11_gram100_run0Rows.map Grid.ofRows
private theorem box27970_11_gram100_run0_eq : (box27970_11_gram98_right.bind (run row27970Orientation.signs 19 0x21b66182b281827161b021b0b2a6a25352b0a3b961b881b3ba4353b143b152b150b1b451b031)) = box27970_11_gram100_run0 := by decide +kernel

private theorem box27970_11_gram100_run : box27970_11_gram98_right.bind (run row27970Orientation.signs 19 0x21b66182b281827161b021b0b2a6a25352b0a3b961b881b3ba4353b143b152b150b1b451b031) = box27970_11_gram100_run0 :=
  box27970_11_gram100_run0_eq

def box27970_11_gram100 : Tree 12 := .close 19 0x21b66182b281827161b021b0b2a6a25352b0a3b961b881b3ba4353b143b152b150b1b451b031
private theorem box27970_11_gram100_checked : box27970_11_gram100.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram100_run (by decide +kernel)

def box27970_11_gram98 : Tree 12 := .split 6 0x321021b0a39595b353b1b031 1 11 (80576053334763) box27970_11_gram99 box27970_11_gram100
private theorem box27970_11_gram98_checked : box27970_11_gram98.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram98_run box27970_11_gram98_left_eq box27970_11_gram98_right_eq box27970_11_gram99_checked box27970_11_gram100_checked

private def box27970_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram97_right.bind (run row27970Orientation.signs 32 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253ba4352b132b152b021b03210a3b9b2a68193a253ba4352b021b03210a3b9b2a691b3a253ba43527121b0521091b8a39598b395b381b3504353b143b150b1b031))).map Grid.toRows)
private def box27970_11_gram101_run0 : Option (Grid 12) := box27970_11_gram101_run0Rows.map Grid.ofRows
private theorem box27970_11_gram101_run0_eq : (box27970_11_gram97_right.bind (run row27970Orientation.signs 32 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253ba4352b132b152b021b03210a3b9b2a68193a253ba4352b021b03210a3b9b2a691b3a253ba43527121b0521091b8a39598b395b381b3504353b143b150b1b031)) = box27970_11_gram101_run0 := by decide +kernel

private def box27970_11_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram101_run0.bind (run row27970Orientation.signs 32 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253))).map Grid.toRows)
private def box27970_11_gram101_run32 : Option (Grid 12) := box27970_11_gram101_run32Rows.map Grid.ofRows
private theorem box27970_11_gram101_run32_eq : (box27970_11_gram101_run0.bind (run row27970Orientation.signs 32 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253)) = box27970_11_gram101_run32 := by decide +kernel

private def box27970_11_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram101_run32.bind (run row27970Orientation.signs 11 0xb251213052a992b832b8a2b6b2a682a69283a253ba43))).map Grid.toRows)
private def box27970_11_gram101_run64 : Option (Grid 12) := box27970_11_gram101_run64Rows.map Grid.ofRows
private theorem box27970_11_gram101_run64_eq : (box27970_11_gram101_run32.bind (run row27970Orientation.signs 11 0xb251213052a992b832b8a2b6b2a682a69283a253ba43)) = box27970_11_gram101_run64 := by decide +kernel

private theorem box27970_11_gram101_run : box27970_11_gram97_right.bind (run row27970Orientation.signs 75 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253ba4352b132b152b021b03210a3b9b2a68193a253ba4352b021b03210a3b9b2a691b3a253ba43527121b0521091b8a39598b395b381b3504353b143b150b1b031) = box27970_11_gram101_run64 :=
  run_from_eq row27970Orientation.signs 32 43 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253ba4352b132b152b021b03210a3b9b2a68193a253ba4352b021b03210a3b9b2a691b3a253ba43527121b0521091b8a39598b395b381b3504353b143b150b1b031 box27970_11_gram101_run0_eq (run_from_eq row27970Orientation.signs 32 11 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253 box27970_11_gram101_run32_eq (box27970_11_gram101_run64_eq))

def box27970_11_gram101 : Tree 12 := .close 75 0xb251213052a992b832b8a2b6b2a682a69283a253ba43ba62a35252b132b1b281827121303210a8b9a3b9a2b6b2a65274ba43ba6242b132b1b28182712130a3b9b2a682a6a253ba4352b132b13210a8b9a3b9b2a6a253ba4352b132b152b021b03210a3b9b2a68193a253ba4352b021b03210a3b9b2a691b3a253ba43527121b0521091b8a39598b395b381b3504353b143b150b1b031
private theorem box27970_11_gram101_checked : box27970_11_gram101.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram101_run (by decide +kernel)

def box27970_11_gram97 : Tree 12 := .split 15 0x321021b075b4b27442b1b78171b4b274b78171b4b031b04343b1b781b451 3 11 (-82597577785289) box27970_11_gram98 box27970_11_gram101
private theorem box27970_11_gram97_checked : box27970_11_gram97.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram97_run box27970_11_gram97_left_eq box27970_11_gram97_right_eq box27970_11_gram98_checked box27970_11_gram101_checked

private def box27970_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram96_right.bind (run row27970Orientation.signs 15 0x754171b4b781827171b4b78171b4b781854175b481b471b484b1b781b451))).map Grid.toRows)
private def box27970_11_gram102_run0 : Option (Grid 12) := box27970_11_gram102_run0Rows.map Grid.ofRows
private theorem box27970_11_gram102_run0_eq : (box27970_11_gram96_right.bind (run row27970Orientation.signs 15 0x754171b4b781827171b4b78171b4b781854175b481b471b484b1b781b451)) = box27970_11_gram102_run0 := by decide +kernel

private theorem box27970_11_gram102_run : box27970_11_gram96_right.bind (run row27970Orientation.signs 15 0x754171b4b781827171b4b78171b4b781854175b481b471b484b1b781b451) = box27970_11_gram102_run0 :=
  box27970_11_gram102_run0_eq

private def box27970_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram102_run0 0 0 3 11 (-82597577785289) false).map Grid.toRows)
private def box27970_11_gram102_left : Option (Grid 12) := box27970_11_gram102_leftRows.map Grid.ofRows
private theorem box27970_11_gram102_left_eq : splitChild? row27970Orientation.signs box27970_11_gram102_run0 0 0 3 11 (-82597577785289) false = box27970_11_gram102_left := by decide +kernel

private def box27970_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram102_run0 0 0 3 11 (-82597577785289) true).map Grid.toRows)
private def box27970_11_gram102_right : Option (Grid 12) := box27970_11_gram102_rightRows.map Grid.ofRows
private theorem box27970_11_gram102_right_eq : splitChild? row27970Orientation.signs box27970_11_gram102_run0 0 0 3 11 (-82597577785289) true = box27970_11_gram102_right := by decide +kernel

private def box27970_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram102_left.bind (run row27970Orientation.signs 13 0xa8b9ba5363b9a39596b495b3b043534194b843b898b391b343b1))).map Grid.toRows)
private def box27970_11_gram103_run0 : Option (Grid 12) := box27970_11_gram103_run0Rows.map Grid.ofRows
private theorem box27970_11_gram103_run0_eq : (box27970_11_gram102_left.bind (run row27970Orientation.signs 13 0xa8b9ba5363b9a39596b495b3b043534194b843b898b391b343b1)) = box27970_11_gram103_run0 := by decide +kernel

private theorem box27970_11_gram103_run : box27970_11_gram102_left.bind (run row27970Orientation.signs 13 0xa8b9ba5363b9a39596b495b3b043534194b843b898b391b343b1) = box27970_11_gram103_run0 :=
  box27970_11_gram103_run0_eq

private def box27970_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram103_run0 0 0 1 11 (102608086506629) false).map Grid.toRows)
private def box27970_11_gram103_left : Option (Grid 12) := box27970_11_gram103_leftRows.map Grid.ofRows
private theorem box27970_11_gram103_left_eq : splitChild? row27970Orientation.signs box27970_11_gram103_run0 0 0 1 11 (102608086506629) false = box27970_11_gram103_left := by decide +kernel

private def box27970_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram103_run0 0 0 1 11 (102608086506629) true).map Grid.toRows)
private def box27970_11_gram103_right : Option (Grid 12) := box27970_11_gram103_rightRows.map Grid.ofRows
private theorem box27970_11_gram103_right_eq : splitChild? row27970Orientation.signs box27970_11_gram103_run0 0 0 1 11 (102608086506629) true = box27970_11_gram103_right := by decide +kernel

private def box27970_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram103_left.bind (run row27970Orientation.signs 32 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a25382b152b170b1b78182715271b7417541534121b0327094b873b864a8a39585b463b471b470b4b274705495b364b381b384b153b143b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_11_gram104_run0 : Option (Grid 12) := box27970_11_gram104_run0Rows.map Grid.ofRows
private theorem box27970_11_gram104_run0_eq : (box27970_11_gram103_left.bind (run row27970Orientation.signs 32 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a25382b152b170b1b78182715271b7417541534121b0327094b873b864a8a39585b463b471b470b4b274705495b364b381b384b153b143b150b140b1b451b741b031)) = box27970_11_gram104_run0 := by decide +kernel

private def box27970_11_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram104_run0.bind (run row27970Orientation.signs 32 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a253))).map Grid.toRows)
private def box27970_11_gram104_run32 : Option (Grid 12) := box27970_11_gram104_run32Rows.map Grid.ofRows
private theorem box27970_11_gram104_run32_eq : (box27970_11_gram104_run0.bind (run row27970Orientation.signs 32 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a253)) = box27970_11_gram104_run32 := by decide +kernel

private def box27970_11_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram104_run32.bind (run row27970Orientation.signs 32 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287))).map Grid.toRows)
private def box27970_11_gram104_run64 : Option (Grid 12) := box27970_11_gram104_run64Rows.map Grid.ofRows
private theorem box27970_11_gram104_run64_eq : (box27970_11_gram104_run32.bind (run row27970Orientation.signs 32 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287)) = box27970_11_gram104_run64 := by decide +kernel

private def box27970_11_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram104_run64.bind (run row27970Orientation.signs 24 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a253))).map Grid.toRows)
private def box27970_11_gram104_run96 : Option (Grid 12) := box27970_11_gram104_run96Rows.map Grid.ofRows
private theorem box27970_11_gram104_run96_eq : (box27970_11_gram104_run64.bind (run row27970Orientation.signs 24 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a253)) = box27970_11_gram104_run96 := by decide +kernel

private theorem box27970_11_gram104_run : box27970_11_gram103_left.bind (run row27970Orientation.signs 120 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a25382b152b170b1b78182715271b7417541534121b0327094b873b864a8a39585b463b471b470b4b274705495b364b381b384b153b143b150b140b1b451b741b031) = box27970_11_gram104_run96 :=
  run_from_eq row27970Orientation.signs 32 88 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a25382b152b170b1b78182715271b7417541534121b0327094b873b864a8a39585b463b471b470b4b274705495b364b381b384b153b143b150b140b1b451b741b031 box27970_11_gram104_run0_eq (run_from_eq row27970Orientation.signs 32 56 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a253 box27970_11_gram104_run32_eq (run_from_eq row27970Orientation.signs 32 24 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287 box27970_11_gram104_run64_eq (box27970_11_gram104_run96_eq)))

def box27970_11_gram104 : Tree 12 := .close 120 0xa952a53252b1a281b27192718271a82121303210a8b9a3b982b932b997b852972197a2b6b2a692a571b4a194ba93a25391b2a35252b1b781b2719271972121b094a03250ba4097b85297b2a692a532a571b45274a253a06252b142b1b781a2819271827142b021b03210a8b997b85287b2a692a671b4a184ba53a2539253a0539053605352b1b7818271754121b03270a8b963b973b85287b2a6a39596b465b492b471b470b495b385b365b3ba53a25382b152b170b1b78182715271b7417541534121b0327094b873b864a8a39585b463b471b470b4b274705495b364b381b384b153b143b150b140b1b451b741b031
private theorem box27970_11_gram104_checked : box27970_11_gram104.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram103_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram104_run (by decide +kernel)

private def box27970_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram103_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_11_gram105_run0 : Option (Grid 12) := box27970_11_gram105_run0Rows.map Grid.ofRows
private theorem box27970_11_gram105_run0_eq : (box27970_11_gram103_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_11_gram105_run0 := by decide +kernel

private theorem box27970_11_gram105_run : box27970_11_gram103_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_11_gram105_run0 :=
  box27970_11_gram105_run0_eq

def box27970_11_gram105 : Tree 12 := .close 1 0x41b5
private theorem box27970_11_gram105_checked : box27970_11_gram105.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram103_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram105_run (by decide +kernel)

def box27970_11_gram103 : Tree 12 := .split 13 0xa8b9ba5363b9a39596b495b3b043534194b843b898b391b343b1 1 11 (102608086506629) box27970_11_gram104 box27970_11_gram105
private theorem box27970_11_gram103_checked : box27970_11_gram103.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram102_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram103_run box27970_11_gram103_left_eq box27970_11_gram103_right_eq box27970_11_gram104_checked box27970_11_gram105_checked

private def box27970_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram102_right.bind (run row27970Orientation.signs 21 0x3210528782b321b03210b27442b021b0a8b9b274ba53a39595b385b35341b031403143b898b3b04343b1))).map Grid.toRows)
private def box27970_11_gram106_run0 : Option (Grid 12) := box27970_11_gram106_run0Rows.map Grid.ofRows
private theorem box27970_11_gram106_run0_eq : (box27970_11_gram102_right.bind (run row27970Orientation.signs 21 0x3210528782b321b03210b27442b021b0a8b9b274ba53a39595b385b35341b031403143b898b3b04343b1)) = box27970_11_gram106_run0 := by decide +kernel

private theorem box27970_11_gram106_run : box27970_11_gram102_right.bind (run row27970Orientation.signs 21 0x3210528782b321b03210b27442b021b0a8b9b274ba53a39595b385b35341b031403143b898b3b04343b1) = box27970_11_gram106_run0 :=
  box27970_11_gram106_run0_eq

private def box27970_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram106_run0 0 0 1 11 (102608086506629) false).map Grid.toRows)
private def box27970_11_gram106_left : Option (Grid 12) := box27970_11_gram106_leftRows.map Grid.ofRows
private theorem box27970_11_gram106_left_eq : splitChild? row27970Orientation.signs box27970_11_gram106_run0 0 0 1 11 (102608086506629) false = box27970_11_gram106_left := by decide +kernel

private def box27970_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram106_run0 0 0 1 11 (102608086506629) true).map Grid.toRows)
private def box27970_11_gram106_right : Option (Grid 12) := box27970_11_gram106_rightRows.map Grid.ofRows
private theorem box27970_11_gram106_right_eq : splitChild? row27970Orientation.signs box27970_11_gram106_run0 0 0 1 11 (102608086506629) true = box27970_11_gram106_right := by decide +kernel

private def box27970_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram106_left.bind (run row27970Orientation.signs 32 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a671b4a184ba53a053ba43a06260b1b781a2818271b741534161b021b0a8b961b8b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031))).map Grid.toRows)
private def box27970_11_gram107_run0 : Option (Grid 12) := box27970_11_gram107_run0Rows.map Grid.ofRows
private theorem box27970_11_gram107_run0_eq : (box27970_11_gram106_left.bind (run row27970Orientation.signs 32 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a671b4a184ba53a053ba43a06260b1b781a2818271b741534161b021b0a8b961b8b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031)) = box27970_11_gram107_run0 := by decide +kernel

private def box27970_11_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram107_run0.bind (run row27970Orientation.signs 12 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a6))).map Grid.toRows)
private def box27970_11_gram107_run32 : Option (Grid 12) := box27970_11_gram107_run32Rows.map Grid.ofRows
private theorem box27970_11_gram107_run32_eq : (box27970_11_gram107_run0.bind (run row27970Orientation.signs 12 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a6)) = box27970_11_gram107_run32 := by decide +kernel

private theorem box27970_11_gram107_run : box27970_11_gram106_left.bind (run row27970Orientation.signs 44 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a671b4a184ba53a053ba43a06260b1b781a2818271b741534161b021b0a8b961b8b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031) = box27970_11_gram107_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a671b4a184ba53a053ba43a06260b1b781a2818271b741534161b021b0a8b961b8b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031 box27970_11_gram107_run0_eq (box27970_11_gram107_run32_eq)

def box27970_11_gram107 : Tree 12 := .close 44 0xa2b6a2b4ba6242b1a281b271827121b0ba40a8b9b2a682a671b4a184ba53a053ba43a06260b1b781a2818271b741534161b021b0a8b961b8b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031
private theorem box27970_11_gram107_checked : box27970_11_gram107.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram107_run (by decide +kernel)

private def box27970_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram106_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_11_gram108_run0 : Option (Grid 12) := box27970_11_gram108_run0Rows.map Grid.ofRows
private theorem box27970_11_gram108_run0_eq : (box27970_11_gram106_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_11_gram108_run0 := by decide +kernel

private theorem box27970_11_gram108_run : box27970_11_gram106_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_11_gram108_run0 :=
  box27970_11_gram108_run0_eq

def box27970_11_gram108 : Tree 12 := .close 1 0x41b5
private theorem box27970_11_gram108_checked : box27970_11_gram108.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram108_run (by decide +kernel)

def box27970_11_gram106 : Tree 12 := .split 21 0x3210528782b321b03210b27442b021b0a8b9b274ba53a39595b385b35341b031403143b898b3b04343b1 1 11 (102608086506629) box27970_11_gram107 box27970_11_gram108
private theorem box27970_11_gram106_checked : box27970_11_gram106.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram102_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram106_run box27970_11_gram106_left_eq box27970_11_gram106_right_eq box27970_11_gram107_checked box27970_11_gram108_checked

def box27970_11_gram102 : Tree 12 := .split 15 0x754171b4b781827171b4b78171b4b781854175b481b471b484b1b781b451 3 11 (-82597577785289) box27970_11_gram103 box27970_11_gram106
private theorem box27970_11_gram102_checked : box27970_11_gram102.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram102_run box27970_11_gram102_left_eq box27970_11_gram102_right_eq box27970_11_gram103_checked box27970_11_gram106_checked

def box27970_11_gram96 : Tree 12 := .split 1 0x43b8 1 11 (91592069920696) box27970_11_gram97 box27970_11_gram102
theorem box27970_11_gram96_checked : box27970_11_gram96.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram96_run box27970_11_gram96_left_eq box27970_11_gram96_right_eq box27970_11_gram97_checked box27970_11_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
