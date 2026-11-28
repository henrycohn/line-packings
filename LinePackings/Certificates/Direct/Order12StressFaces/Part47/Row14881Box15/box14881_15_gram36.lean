module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram35_left.bind (run row14881Orientation.signs 11 0xa753a5b9a39895b375b3a8b953b8a59895b3b093b983))).map Grid.toRows)
private def box14881_15_gram36_run0 : Option (Grid 12) := box14881_15_gram36_run0Rows.map Grid.ofRows
private theorem box14881_15_gram36_run0_eq : (box14881_15_gram35_left.bind (run row14881Orientation.signs 11 0xa753a5b9a39895b375b3a8b953b8a59895b3b093b983)) = box14881_15_gram36_run0 := by decide +kernel

private theorem box14881_15_gram36_run : box14881_15_gram35_left.bind (run row14881Orientation.signs 11 0xa753a5b9a39895b375b3a8b953b8a59895b3b093b983) = box14881_15_gram36_run0 :=
  box14881_15_gram36_run0_eq

private def box14881_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram36_run0 0 0 1 11 (107564843575432) false).map Grid.toRows)
private def box14881_15_gram36_left : Option (Grid 12) := box14881_15_gram36_leftRows.map Grid.ofRows
private theorem box14881_15_gram36_left_eq : splitChild? row14881Orientation.signs box14881_15_gram36_run0 0 0 1 11 (107564843575432) false = box14881_15_gram36_left := by decide +kernel

private def box14881_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram36_run0 0 0 1 11 (107564843575432) true).map Grid.toRows)
private def box14881_15_gram36_right : Option (Grid 12) := box14881_15_gram36_rightRows.map Grid.ofRows
private theorem box14881_15_gram36_right_eq : splitChild? row14881Orientation.signs box14881_15_gram36_run0 0 0 1 11 (107564843575432) true = box14881_15_gram36_right := by decide +kernel

private def box14881_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram36_left.bind (run row14881Orientation.signs 3 0x51b843b1b081))).map Grid.toRows)
private def box14881_15_gram37_run0 : Option (Grid 12) := box14881_15_gram37_run0Rows.map Grid.ofRows
private theorem box14881_15_gram37_run0_eq : (box14881_15_gram36_left.bind (run row14881Orientation.signs 3 0x51b843b1b081)) = box14881_15_gram37_run0 := by decide +kernel

private theorem box14881_15_gram37_run : box14881_15_gram36_left.bind (run row14881Orientation.signs 3 0x51b843b1b081) = box14881_15_gram37_run0 :=
  box14881_15_gram37_run0_eq

private def box14881_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram37_run0 0 0 3 11 (-92225370925476) false).map Grid.toRows)
private def box14881_15_gram37_left : Option (Grid 12) := box14881_15_gram37_leftRows.map Grid.ofRows
private theorem box14881_15_gram37_left_eq : splitChild? row14881Orientation.signs box14881_15_gram37_run0 0 0 3 11 (-92225370925476) false = box14881_15_gram37_left := by decide +kernel

private def box14881_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram37_run0 0 0 3 11 (-92225370925476) true).map Grid.toRows)
private def box14881_15_gram37_right : Option (Grid 12) := box14881_15_gram37_rightRows.map Grid.ofRows
private theorem box14881_15_gram37_right_eq : splitChild? row14881Orientation.signs box14881_15_gram37_run0 0 0 3 11 (-92225370925476) true = box14881_15_gram37_right := by decide +kernel

private def box14881_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram37_left.bind (run row14881Orientation.signs 32 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3819391735073b2536592b05240b192b032b0948096b7b295b67595b375b39783b08365738073507392b075b853b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_15_gram38_run0 : Option (Grid 12) := box14881_15_gram38_run0Rows.map Grid.ofRows
private theorem box14881_15_gram38_run0_eq : (box14881_15_gram37_left.bind (run row14881Orientation.signs 32 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3819391735073b2536592b05240b192b032b0948096b7b295b67595b375b39783b08365738073507392b075b853b8b295928587b395b392b3b093b983b07343b1)) = box14881_15_gram38_run0 := by decide +kernel

private def box14881_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram38_run0.bind (run row14881Orientation.signs 23 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3))).map Grid.toRows)
private def box14881_15_gram38_run32 : Option (Grid 12) := box14881_15_gram38_run32Rows.map Grid.ofRows
private theorem box14881_15_gram38_run32_eq : (box14881_15_gram38_run0.bind (run row14881Orientation.signs 23 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3)) = box14881_15_gram38_run32 := by decide +kernel

private theorem box14881_15_gram38_run : box14881_15_gram37_left.bind (run row14881Orientation.signs 55 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3819391735073b2536592b05240b192b032b0948096b7b295b67595b375b39783b08365738073507392b075b853b8b295928587b395b392b3b093b983b07343b1) = box14881_15_gram38_run32 :=
  run_from_eq row14881Orientation.signs 32 23 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3819391735073b2536592b05240b192b032b0948096b7b295b67595b375b39783b08365738073507392b075b853b8b295928587b395b392b3b093b983b07343b1 box14881_15_gram38_run0_eq (box14881_15_gram38_run32_eq)

def box14881_15_gram38 : Tree 12 := .close 55 0x21b44263b2534362643242b142b032b021b0218064a996b782b5b6756375b653b253b052653294b032b0637590b3819391735073b2536592b05240b192b032b0948096b7b295b67595b375b39783b08365738073507392b075b853b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_15_gram38_checked : box14881_15_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram38_run (by decide +kernel)

private def box14881_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram37_right.bind (run row14881Orientation.signs 32 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375b2536052653294b154b132b06375519391735073b253659240b1b08192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_15_gram39_run0 : Option (Grid 12) := box14881_15_gram39_run0Rows.map Grid.ofRows
private theorem box14881_15_gram39_run0_eq : (box14881_15_gram37_right.bind (run row14881Orientation.signs 32 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375b2536052653294b154b132b06375519391735073b253659240b1b08192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073)) = box14881_15_gram39_run0 := by decide +kernel

private def box14881_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram39_run0.bind (run row14881Orientation.signs 22 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375))).map Grid.toRows)
private def box14881_15_gram39_run32 : Option (Grid 12) := box14881_15_gram39_run32Rows.map Grid.ofRows
private theorem box14881_15_gram39_run32_eq : (box14881_15_gram39_run0.bind (run row14881Orientation.signs 22 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375)) = box14881_15_gram39_run32 := by decide +kernel

private theorem box14881_15_gram39_run : box14881_15_gram37_right.bind (run row14881Orientation.signs 54 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375b2536052653294b154b132b06375519391735073b253659240b1b08192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073) = box14881_15_gram39_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375b2536052653294b154b132b06375519391735073b253659240b1b08192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073 box14881_15_gram39_run0_eq (box14881_15_gram39_run32_eq)

def box14881_15_gram39 : Tree 12 := .close 54 0x64b1b671b641618064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b094806375b2536052653294b154b132b06375519391735073b253659240b1b08192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073
private theorem box14881_15_gram39_checked : box14881_15_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram39_run (by decide +kernel)

def box14881_15_gram37 : Tree 12 := .split 3 0x51b843b1b081 3 11 (-92225370925476) box14881_15_gram38 box14881_15_gram39
private theorem box14881_15_gram37_checked : box14881_15_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram37_run box14881_15_gram37_left_eq box14881_15_gram37_right_eq box14881_15_gram38_checked box14881_15_gram39_checked

private def box14881_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram36_right.bind (run row14881Orientation.signs 4 0x425154b151b374b1))).map Grid.toRows)
private def box14881_15_gram40_run0 : Option (Grid 12) := box14881_15_gram40_run0Rows.map Grid.ofRows
private theorem box14881_15_gram40_run0_eq : (box14881_15_gram36_right.bind (run row14881Orientation.signs 4 0x425154b151b374b1)) = box14881_15_gram40_run0 := by decide +kernel

private theorem box14881_15_gram40_run : box14881_15_gram36_right.bind (run row14881Orientation.signs 4 0x425154b151b374b1) = box14881_15_gram40_run0 :=
  box14881_15_gram40_run0_eq

private def box14881_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram40_run0 0 0 3 11 (-92225370925476) false).map Grid.toRows)
private def box14881_15_gram40_left : Option (Grid 12) := box14881_15_gram40_leftRows.map Grid.ofRows
private theorem box14881_15_gram40_left_eq : splitChild? row14881Orientation.signs box14881_15_gram40_run0 0 0 3 11 (-92225370925476) false = box14881_15_gram40_left := by decide +kernel

private def box14881_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram40_run0 0 0 3 11 (-92225370925476) true).map Grid.toRows)
private def box14881_15_gram40_right : Option (Grid 12) := box14881_15_gram40_rightRows.map Grid.ofRows
private theorem box14881_15_gram40_right_eq : splitChild? row14881Orientation.signs box14881_15_gram40_run0 0 0 3 11 (-92225370925476) true = box14881_15_gram40_right := by decide +kernel

private def box14881_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram40_left.bind (run row14881Orientation.signs 32 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b375b381939783807392534253a54392b032b021b0324053b8a395b2959285a394a57487b395b375b394b374b354b392b342b391b370b3b983745343b140b1b031))).map Grid.toRows)
private def box14881_15_gram41_run0 : Option (Grid 12) := box14881_15_gram41_run0Rows.map Grid.ofRows
private theorem box14881_15_gram41_run0_eq : (box14881_15_gram40_left.bind (run row14881Orientation.signs 32 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b375b381939783807392534253a54392b032b021b0324053b8a395b2959285a394a57487b395b375b394b374b354b392b342b391b370b3b983745343b140b1b031)) = box14881_15_gram41_run0 := by decide +kernel

private def box14881_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram41_run0.bind (run row14881Orientation.signs 14 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b3))).map Grid.toRows)
private def box14881_15_gram41_run32 : Option (Grid 12) := box14881_15_gram41_run32Rows.map Grid.ofRows
private theorem box14881_15_gram41_run32_eq : (box14881_15_gram41_run0.bind (run row14881Orientation.signs 14 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b3)) = box14881_15_gram41_run32 := by decide +kernel

private theorem box14881_15_gram41_run : box14881_15_gram40_left.bind (run row14881Orientation.signs 46 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b375b381939783807392534253a54392b032b021b0324053b8a395b2959285a394a57487b395b375b394b374b354b392b342b391b370b3b983745343b140b1b031) = box14881_15_gram41_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b375b381939783807392534253a54392b032b021b0324053b8a395b2959285a394a57487b395b375b394b374b354b392b342b391b370b3b983745343b140b1b031 box14881_15_gram41_run0_eq (box14881_15_gram41_run32_eq)

def box14881_15_gram41 : Tree 12 := .close 46 0xa43242b12180324042a994b7a27682b5a795a395b295a295729595b375b381939783807392534253a54392b032b021b0324053b8a395b2959285a394a57487b395b375b394b374b354b392b342b391b370b3b983745343b140b1b031
private theorem box14881_15_gram41_checked : box14881_15_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram41_run (by decide +kernel)

private def box14881_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram40_right.bind (run row14881Orientation.signs 32 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453b253659292b042b032b0948096b7b295b67595b375b354b3819397836573807340b192b053b86397b295928597b387b395b375b392b391b3b093b983b07343b1))).map Grid.toRows)
private def box14881_15_gram42_run0 : Option (Grid 12) := box14881_15_gram42_run0Rows.map Grid.ofRows
private theorem box14881_15_gram42_run0_eq : (box14881_15_gram40_right.bind (run row14881Orientation.signs 32 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453b253659292b042b032b0948096b7b295b67595b375b354b3819397836573807340b192b053b86397b295928597b387b395b375b392b391b3b093b983b07343b1)) = box14881_15_gram42_run0 := by decide +kernel

private def box14881_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram42_run0.bind (run row14881Orientation.signs 32 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453))).map Grid.toRows)
private def box14881_15_gram42_run32 : Option (Grid 12) := box14881_15_gram42_run32Rows.map Grid.ofRows
private theorem box14881_15_gram42_run32_eq : (box14881_15_gram42_run0.bind (run row14881Orientation.signs 32 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453)) = box14881_15_gram42_run32 := by decide +kernel

private def box14881_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram42_run32.bind (run row14881Orientation.signs 1 0x9576))).map Grid.toRows)
private def box14881_15_gram42_run64 : Option (Grid 12) := box14881_15_gram42_run64Rows.map Grid.ofRows
private theorem box14881_15_gram42_run64_eq : (box14881_15_gram42_run32.bind (run row14881Orientation.signs 1 0x9576)) = box14881_15_gram42_run64 := by decide +kernel

private theorem box14881_15_gram42_run : box14881_15_gram40_right.bind (run row14881Orientation.signs 65 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453b253659292b042b032b0948096b7b295b67595b375b354b3819397836573807340b192b053b86397b295928597b387b395b375b392b391b3b093b983b07343b1) = box14881_15_gram42_run64 :=
  run_from_eq row14881Orientation.signs 32 33 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453b253659292b042b032b0948096b7b295b67595b375b354b3819397836573807340b192b053b86397b295928597b387b395b375b392b391b3b093b983b07343b1 box14881_15_gram42_run0_eq (run_from_eq row14881Orientation.signs 32 1 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453 box14881_15_gram42_run32_eq (box14881_15_gram42_run64_eq))

def box14881_15_gram42 : Tree 12 := .close 65 0x957696a494b364534362653242b132b0218064a996b794a6427682b596756375b6536453b253653232b064a996b77295b67596756375b253653232b094b763757453b253659292b042b032b0948096b7b295b67595b375b354b3819397836573807340b192b053b86397b295928597b387b395b375b392b391b3b093b983b07343b1
private theorem box14881_15_gram42_checked : box14881_15_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram42_run (by decide +kernel)

def box14881_15_gram40 : Tree 12 := .split 4 0x425154b151b374b1 3 11 (-92225370925476) box14881_15_gram41 box14881_15_gram42
private theorem box14881_15_gram40_checked : box14881_15_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram40_run box14881_15_gram40_left_eq box14881_15_gram40_right_eq box14881_15_gram41_checked box14881_15_gram42_checked

def box14881_15_gram36 : Tree 12 := .split 11 0xa753a5b9a39895b375b3a8b953b8a59895b3b093b983 1 11 (107564843575432) box14881_15_gram37 box14881_15_gram40
theorem box14881_15_gram36_checked : box14881_15_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram36_run box14881_15_gram36_left_eq box14881_15_gram36_right_eq box14881_15_gram37_checked box14881_15_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
