module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.Bounds

/-! # Gram checks for row 14881 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_9_gram12_run : box14881_9_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram0_right

private def box14881_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram0_right 0 0 3 11 (-108863841370843) false).map Grid.toRows)
private def box14881_9_gram12_left : Option (Grid 12) := box14881_9_gram12_leftRows.map Grid.ofRows
private theorem box14881_9_gram12_left_eq : splitChild? row14881Orientation.signs box14881_9_gram0_right 0 0 3 11 (-108863841370843) false = box14881_9_gram12_left := by decide +kernel

private def box14881_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram0_right 0 0 3 11 (-108863841370843) true).map Grid.toRows)
private def box14881_9_gram12_right : Option (Grid 12) := box14881_9_gram12_rightRows.map Grid.ofRows
private theorem box14881_9_gram12_right_eq : splitChild? row14881Orientation.signs box14881_9_gram0_right 0 0 3 11 (-108863841370843) true = box14881_9_gram12_right := by decide +kernel

private def box14881_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram12_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram13_run0 : Option (Grid 12) := box14881_9_gram13_run0Rows.map Grid.ofRows
private theorem box14881_9_gram13_run0_eq : (box14881_9_gram12_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram13_run0 := by decide +kernel

private theorem box14881_9_gram13_run : box14881_9_gram12_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram13_run0 :=
  box14881_9_gram13_run0_eq

def box14881_9_gram13 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram13_checked : box14881_9_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram13_run (by decide +kernel)

private theorem box14881_9_gram14_run : box14881_9_gram12_right.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram12_right :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram12_right

private def box14881_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram12_right 0 0 1 11 (137500653517131) false).map Grid.toRows)
private def box14881_9_gram14_left : Option (Grid 12) := box14881_9_gram14_leftRows.map Grid.ofRows
private theorem box14881_9_gram14_left_eq : splitChild? row14881Orientation.signs box14881_9_gram12_right 0 0 1 11 (137500653517131) false = box14881_9_gram14_left := by decide +kernel

private def box14881_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram12_right 0 0 1 11 (137500653517131) true).map Grid.toRows)
private def box14881_9_gram14_right : Option (Grid 12) := box14881_9_gram14_rightRows.map Grid.ofRows
private theorem box14881_9_gram14_right_eq : splitChild? row14881Orientation.signs box14881_9_gram12_right 0 0 1 11 (137500653517131) true = box14881_9_gram14_right := by decide +kernel

private theorem box14881_9_gram15_run : box14881_9_gram14_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram14_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram14_left

private def box14881_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram14_left 0 0 3 11 (-81265813997414) false).map Grid.toRows)
private def box14881_9_gram15_left : Option (Grid 12) := box14881_9_gram15_leftRows.map Grid.ofRows
private theorem box14881_9_gram15_left_eq : splitChild? row14881Orientation.signs box14881_9_gram14_left 0 0 3 11 (-81265813997414) false = box14881_9_gram15_left := by decide +kernel

private def box14881_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram14_left 0 0 3 11 (-81265813997414) true).map Grid.toRows)
private def box14881_9_gram15_right : Option (Grid 12) := box14881_9_gram15_rightRows.map Grid.ofRows
private theorem box14881_9_gram15_right_eq : splitChild? row14881Orientation.signs box14881_9_gram14_left 0 0 3 11 (-81265813997414) true = box14881_9_gram15_right := by decide +kernel

private theorem box14881_9_gram16_run : box14881_9_gram15_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram15_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram15_left

private def box14881_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram15_left 0 0 1 11 (119843649557327) false).map Grid.toRows)
private def box14881_9_gram16_left : Option (Grid 12) := box14881_9_gram16_leftRows.map Grid.ofRows
private theorem box14881_9_gram16_left_eq : splitChild? row14881Orientation.signs box14881_9_gram15_left 0 0 1 11 (119843649557327) false = box14881_9_gram16_left := by decide +kernel

private def box14881_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram15_left 0 0 1 11 (119843649557327) true).map Grid.toRows)
private def box14881_9_gram16_right : Option (Grid 12) := box14881_9_gram16_rightRows.map Grid.ofRows
private theorem box14881_9_gram16_right_eq : splitChild? row14881Orientation.signs box14881_9_gram15_left 0 0 1 11 (119843649557327) true = box14881_9_gram16_right := by decide +kernel

private theorem box14881_9_gram17_run : box14881_9_gram16_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram16_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram16_left

private def box14881_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram16_left 0 0 3 11 (-95064827684129) false).map Grid.toRows)
private def box14881_9_gram17_left : Option (Grid 12) := box14881_9_gram17_leftRows.map Grid.ofRows
private theorem box14881_9_gram17_left_eq : splitChild? row14881Orientation.signs box14881_9_gram16_left 0 0 3 11 (-95064827684129) false = box14881_9_gram17_left := by decide +kernel

private def box14881_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram16_left 0 0 3 11 (-95064827684129) true).map Grid.toRows)
private def box14881_9_gram17_right : Option (Grid 12) := box14881_9_gram17_rightRows.map Grid.ofRows
private theorem box14881_9_gram17_right_eq : splitChild? row14881Orientation.signs box14881_9_gram16_left 0 0 3 11 (-95064827684129) true = box14881_9_gram17_right := by decide +kernel

private def box14881_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram17_left.bind (run row14881Orientation.signs 18 0x2150519391735073b05295b351b3709397838073507375b853b8a59887b395b3b093b983))).map Grid.toRows)
private def box14881_9_gram18_run0 : Option (Grid 12) := box14881_9_gram18_run0Rows.map Grid.ofRows
private theorem box14881_9_gram18_run0_eq : (box14881_9_gram17_left.bind (run row14881Orientation.signs 18 0x2150519391735073b05295b351b3709397838073507375b853b8a59887b395b3b093b983)) = box14881_9_gram18_run0 := by decide +kernel

private theorem box14881_9_gram18_run : box14881_9_gram17_left.bind (run row14881Orientation.signs 18 0x2150519391735073b05295b351b3709397838073507375b853b8a59887b395b3b093b983) = box14881_9_gram18_run0 :=
  box14881_9_gram18_run0_eq

private def box14881_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram18_run0 0 0 1 11 (111015147577425) false).map Grid.toRows)
private def box14881_9_gram18_left : Option (Grid 12) := box14881_9_gram18_leftRows.map Grid.ofRows
private theorem box14881_9_gram18_left_eq : splitChild? row14881Orientation.signs box14881_9_gram18_run0 0 0 1 11 (111015147577425) false = box14881_9_gram18_left := by decide +kernel

private def box14881_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram18_run0 0 0 1 11 (111015147577425) true).map Grid.toRows)
private def box14881_9_gram18_right : Option (Grid 12) := box14881_9_gram18_rightRows.map Grid.ofRows
private theorem box14881_9_gram18_right_eq : splitChild? row14881Orientation.signs box14881_9_gram18_run0 0 0 1 11 (111015147577425) true = box14881_9_gram18_right := by decide +kernel

private def box14881_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram18_left.bind (run row14881Orientation.signs 4 0x948043b1408184b0))).map Grid.toRows)
private def box14881_9_gram19_run0 : Option (Grid 12) := box14881_9_gram19_run0Rows.map Grid.ofRows
private theorem box14881_9_gram19_run0_eq : (box14881_9_gram18_left.bind (run row14881Orientation.signs 4 0x948043b1408184b0)) = box14881_9_gram19_run0 := by decide +kernel

private theorem box14881_9_gram19_run : box14881_9_gram18_left.bind (run row14881Orientation.signs 4 0x948043b1408184b0) = box14881_9_gram19_run0 :=
  box14881_9_gram19_run0_eq

private def box14881_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram19_run0 0 0 3 11 (-101964334527486) false).map Grid.toRows)
private def box14881_9_gram19_left : Option (Grid 12) := box14881_9_gram19_leftRows.map Grid.ofRows
private theorem box14881_9_gram19_left_eq : splitChild? row14881Orientation.signs box14881_9_gram19_run0 0 0 3 11 (-101964334527486) false = box14881_9_gram19_left := by decide +kernel

private def box14881_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram19_run0 0 0 3 11 (-101964334527486) true).map Grid.toRows)
private def box14881_9_gram19_right : Option (Grid 12) := box14881_9_gram19_rightRows.map Grid.ofRows
private theorem box14881_9_gram19_right_eq : splitChild? row14881Orientation.signs box14881_9_gram19_run0 0 0 3 11 (-101964334527486) true = box14881_9_gram19_right := by decide +kernel

private def box14881_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram19_left.bind (run row14881Orientation.signs 24 0x327663a5a3957253a543a592659292b032b0b25053b896b79285a39495b375b394b354b392b3b983b05350b243b1b031))).map Grid.toRows)
private def box14881_9_gram20_run0 : Option (Grid 12) := box14881_9_gram20_run0Rows.map Grid.ofRows
private theorem box14881_9_gram20_run0_eq : (box14881_9_gram19_left.bind (run row14881Orientation.signs 24 0x327663a5a3957253a543a592659292b032b0b25053b896b79285a39495b375b394b354b392b3b983b05350b243b1b031)) = box14881_9_gram20_run0 := by decide +kernel

private theorem box14881_9_gram20_run : box14881_9_gram19_left.bind (run row14881Orientation.signs 24 0x327663a5a3957253a543a592659292b032b0b25053b896b79285a39495b375b394b354b392b3b983b05350b243b1b031) = box14881_9_gram20_run0 :=
  box14881_9_gram20_run0_eq

def box14881_9_gram20 : Tree 12 := .close 24 0x327663a5a3957253a543a592659292b032b0b25053b896b79285a39495b375b394b354b392b3b983b05350b243b1b031
private theorem box14881_9_gram20_checked : box14881_9_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram20_run (by decide +kernel)

private def box14881_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram19_right.bind (run row14881Orientation.signs 32 0x643242b142b032b021b0213064a932b896b782b5b67596756375b2536592b05292b032b096b7b29595b375b39783507392b1927194b021b072b975b853b8b295928587b395b392b390b3b983b083))).map Grid.toRows)
private def box14881_9_gram21_run0 : Option (Grid 12) := box14881_9_gram21_run0Rows.map Grid.ofRows
private theorem box14881_9_gram21_run0_eq : (box14881_9_gram19_right.bind (run row14881Orientation.signs 32 0x643242b142b032b021b0213064a932b896b782b5b67596756375b2536592b05292b032b096b7b29595b375b39783507392b1927194b021b072b975b853b8b295928587b395b392b390b3b983b083)) = box14881_9_gram21_run0 := by decide +kernel

private def box14881_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram21_run0.bind (run row14881Orientation.signs 7 0x643242b142b032b021b0213064a9))).map Grid.toRows)
private def box14881_9_gram21_run32 : Option (Grid 12) := box14881_9_gram21_run32Rows.map Grid.ofRows
private theorem box14881_9_gram21_run32_eq : (box14881_9_gram21_run0.bind (run row14881Orientation.signs 7 0x643242b142b032b021b0213064a9)) = box14881_9_gram21_run32 := by decide +kernel

private theorem box14881_9_gram21_run : box14881_9_gram19_right.bind (run row14881Orientation.signs 39 0x643242b142b032b021b0213064a932b896b782b5b67596756375b2536592b05292b032b096b7b29595b375b39783507392b1927194b021b072b975b853b8b295928587b395b392b390b3b983b083) = box14881_9_gram21_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x643242b142b032b021b0213064a932b896b782b5b67596756375b2536592b05292b032b096b7b29595b375b39783507392b1927194b021b072b975b853b8b295928587b395b392b390b3b983b083 box14881_9_gram21_run0_eq (box14881_9_gram21_run32_eq)

def box14881_9_gram21 : Tree 12 := .close 39 0x643242b142b032b021b0213064a932b896b782b5b67596756375b2536592b05292b032b096b7b29595b375b39783507392b1927194b021b072b975b853b8b295928587b395b392b390b3b983b083
private theorem box14881_9_gram21_checked : box14881_9_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram21_run (by decide +kernel)

def box14881_9_gram19 : Tree 12 := .split 4 0x948043b1408184b0 3 11 (-101964334527486) box14881_9_gram20 box14881_9_gram21
private theorem box14881_9_gram19_checked : box14881_9_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram19_run box14881_9_gram19_left_eq box14881_9_gram19_right_eq box14881_9_gram20_checked box14881_9_gram21_checked

private def box14881_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram18_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram22_run0 : Option (Grid 12) := box14881_9_gram22_run0Rows.map Grid.ofRows
private theorem box14881_9_gram22_run0_eq : (box14881_9_gram18_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram22_run0 := by decide +kernel

private theorem box14881_9_gram22_run : box14881_9_gram18_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram22_run0 :=
  box14881_9_gram22_run0_eq

def box14881_9_gram22 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram22_checked : box14881_9_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram22_run (by decide +kernel)

def box14881_9_gram18 : Tree 12 := .split 18 0x2150519391735073b05295b351b3709397838073507375b853b8a59887b395b3b093b983 1 11 (111015147577425) box14881_9_gram19 box14881_9_gram22
private theorem box14881_9_gram18_checked : box14881_9_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram18_run box14881_9_gram18_left_eq box14881_9_gram18_right_eq box14881_9_gram19_checked box14881_9_gram22_checked

private def box14881_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram17_right.bind (run row14881Orientation.signs 2 0xb093b983))).map Grid.toRows)
private def box14881_9_gram23_run0 : Option (Grid 12) := box14881_9_gram23_run0Rows.map Grid.ofRows
private theorem box14881_9_gram23_run0_eq : (box14881_9_gram17_right.bind (run row14881Orientation.signs 2 0xb093b983)) = box14881_9_gram23_run0 := by decide +kernel

private theorem box14881_9_gram23_run : box14881_9_gram17_right.bind (run row14881Orientation.signs 2 0xb093b983) = box14881_9_gram23_run0 :=
  box14881_9_gram23_run0_eq

private def box14881_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram23_run0 0 0 1 11 (111015147577425) false).map Grid.toRows)
private def box14881_9_gram23_left : Option (Grid 12) := box14881_9_gram23_leftRows.map Grid.ofRows
private theorem box14881_9_gram23_left_eq : splitChild? row14881Orientation.signs box14881_9_gram23_run0 0 0 1 11 (111015147577425) false = box14881_9_gram23_left := by decide +kernel

private def box14881_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram23_run0 0 0 1 11 (111015147577425) true).map Grid.toRows)
private def box14881_9_gram23_right : Option (Grid 12) := box14881_9_gram23_rightRows.map Grid.ofRows
private theorem box14881_9_gram23_right_eq : splitChild? row14881Orientation.signs box14881_9_gram23_run0 0 0 1 11 (111015147577425) true = box14881_9_gram23_right := by decide +kernel

private def box14881_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram23_left.bind (run row14881Orientation.signs 2 0x84b1b081))).map Grid.toRows)
private def box14881_9_gram24_run0 : Option (Grid 12) := box14881_9_gram24_run0Rows.map Grid.ofRows
private theorem box14881_9_gram24_run0_eq : (box14881_9_gram23_left.bind (run row14881Orientation.signs 2 0x84b1b081)) = box14881_9_gram24_run0 := by decide +kernel

private theorem box14881_9_gram24_run : box14881_9_gram23_left.bind (run row14881Orientation.signs 2 0x84b1b081) = box14881_9_gram24_run0 :=
  box14881_9_gram24_run0_eq

private def box14881_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram24_run0 0 0 3 11 (-88165320840772) false).map Grid.toRows)
private def box14881_9_gram24_left : Option (Grid 12) := box14881_9_gram24_leftRows.map Grid.ofRows
private theorem box14881_9_gram24_left_eq : splitChild? row14881Orientation.signs box14881_9_gram24_run0 0 0 3 11 (-88165320840772) false = box14881_9_gram24_left := by decide +kernel

private def box14881_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram24_run0 0 0 3 11 (-88165320840772) true).map Grid.toRows)
private def box14881_9_gram24_right : Option (Grid 12) := box14881_9_gram24_rightRows.map Grid.ofRows
private theorem box14881_9_gram24_right_eq : splitChild? row14881Orientation.signs box14881_9_gram24_run0 0 0 3 11 (-88165320840772) true = box14881_9_gram24_right := by decide +kernel

private def box14881_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram24_left.bind (run row14881Orientation.signs 32 0x7043746243626342643242b142b0213072b964a932b896b782b596756375b2537253659292b032b094b7b295b05274b17481b08192b0b29595b375b38193978391738073507375b853b896b7928597b387b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_9_gram25_run0 : Option (Grid 12) := box14881_9_gram25_run0Rows.map Grid.ofRows
private theorem box14881_9_gram25_run0_eq : (box14881_9_gram24_left.bind (run row14881Orientation.signs 32 0x7043746243626342643242b142b0213072b964a932b896b782b596756375b2537253659292b032b094b7b295b05274b17481b08192b0b29595b375b38193978391738073507375b853b896b7928597b387b395b392b3b983b07343b1)) = box14881_9_gram25_run0 := by decide +kernel

private def box14881_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram25_run0.bind (run row14881Orientation.signs 14 0x7043746243626342643242b142b0213072b964a932b896b782b59675))).map Grid.toRows)
private def box14881_9_gram25_run32 : Option (Grid 12) := box14881_9_gram25_run32Rows.map Grid.ofRows
private theorem box14881_9_gram25_run32_eq : (box14881_9_gram25_run0.bind (run row14881Orientation.signs 14 0x7043746243626342643242b142b0213072b964a932b896b782b59675)) = box14881_9_gram25_run32 := by decide +kernel

private theorem box14881_9_gram25_run : box14881_9_gram24_left.bind (run row14881Orientation.signs 46 0x7043746243626342643242b142b0213072b964a932b896b782b596756375b2537253659292b032b094b7b295b05274b17481b08192b0b29595b375b38193978391738073507375b853b896b7928597b387b395b392b3b983b07343b1) = box14881_9_gram25_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x7043746243626342643242b142b0213072b964a932b896b782b596756375b2537253659292b032b094b7b295b05274b17481b08192b0b29595b375b38193978391738073507375b853b896b7928597b387b395b392b3b983b07343b1 box14881_9_gram25_run0_eq (box14881_9_gram25_run32_eq)

def box14881_9_gram25 : Tree 12 := .close 46 0x7043746243626342643242b142b0213072b964a932b896b782b596756375b2537253659292b032b094b7b295b05274b17481b08192b0b29595b375b38193978391738073507375b853b896b7928597b387b395b392b3b983b07343b1
private theorem box14881_9_gram25_checked : box14881_9_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram25_run (by decide +kernel)

private def box14881_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram24_right.bind (run row14881Orientation.signs 32 0x864164806180864064a996b786b7b675b6536532603232b09480613032b882b56375b2536592b052605294b092b032b0b295b081408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_9_gram26_run0 : Option (Grid 12) := box14881_9_gram26_run0Rows.map Grid.ofRows
private theorem box14881_9_gram26_run0_eq : (box14881_9_gram24_right.bind (run row14881Orientation.signs 32 0x864164806180864064a996b786b7b675b6536532603232b09480613032b882b56375b2536592b052605294b092b032b0b295b081408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073)) = box14881_9_gram26_run0 := by decide +kernel

private def box14881_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram26_run0.bind (run row14881Orientation.signs 12 0x864164806180864064a996b786b7b675b6536532603232b0))).map Grid.toRows)
private def box14881_9_gram26_run32 : Option (Grid 12) := box14881_9_gram26_run32Rows.map Grid.ofRows
private theorem box14881_9_gram26_run32_eq : (box14881_9_gram26_run0.bind (run row14881Orientation.signs 12 0x864164806180864064a996b786b7b675b6536532603232b0)) = box14881_9_gram26_run32 := by decide +kernel

private theorem box14881_9_gram26_run : box14881_9_gram24_right.bind (run row14881Orientation.signs 44 0x864164806180864064a996b786b7b675b6536532603232b09480613032b882b56375b2536592b052605294b092b032b0b295b081408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073) = box14881_9_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 12 0x864164806180864064a996b786b7b675b6536532603232b09480613032b882b56375b2536592b052605294b092b032b0b295b081408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073 box14881_9_gram26_run0_eq (box14881_9_gram26_run32_eq)

def box14881_9_gram26 : Tree 12 := .close 44 0x864164806180864064a996b786b7b675b6536532603232b09480613032b882b56375b2536592b052605294b092b032b0b295b081408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073
private theorem box14881_9_gram26_checked : box14881_9_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram26_run (by decide +kernel)

def box14881_9_gram24 : Tree 12 := .split 2 0x84b1b081 3 11 (-88165320840772) box14881_9_gram25 box14881_9_gram26
private theorem box14881_9_gram24_checked : box14881_9_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram24_run box14881_9_gram24_left_eq box14881_9_gram24_right_eq box14881_9_gram25_checked box14881_9_gram26_checked

private def box14881_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram23_right.bind (run row14881Orientation.signs 2 0x54b151b3))).map Grid.toRows)
private def box14881_9_gram27_run0 : Option (Grid 12) := box14881_9_gram27_run0Rows.map Grid.ofRows
private theorem box14881_9_gram27_run0_eq : (box14881_9_gram23_right.bind (run row14881Orientation.signs 2 0x54b151b3)) = box14881_9_gram27_run0 := by decide +kernel

private theorem box14881_9_gram27_run : box14881_9_gram23_right.bind (run row14881Orientation.signs 2 0x54b151b3) = box14881_9_gram27_run0 :=
  box14881_9_gram27_run0_eq

private def box14881_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram27_run0 0 0 3 11 (-88165320840772) false).map Grid.toRows)
private def box14881_9_gram27_left : Option (Grid 12) := box14881_9_gram27_leftRows.map Grid.ofRows
private theorem box14881_9_gram27_left_eq : splitChild? row14881Orientation.signs box14881_9_gram27_run0 0 0 3 11 (-88165320840772) false = box14881_9_gram27_left := by decide +kernel

private def box14881_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram27_run0 0 0 3 11 (-88165320840772) true).map Grid.toRows)
private def box14881_9_gram27_right : Option (Grid 12) := box14881_9_gram27_rightRows.map Grid.ofRows
private theorem box14881_9_gram27_right_eq : splitChild? row14881Orientation.signs box14881_9_gram27_run0 0 0 3 11 (-88165320840772) true = box14881_9_gram27_right := by decide +kernel

private def box14881_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram27_left.bind (run row14881Orientation.signs 32 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5b67596756375b253659292b032b094b7b295b05274b192b096b7b29595b375b39783b08380735073745375b853b8928587b395b354b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_9_gram28_run0 : Option (Grid 12) := box14881_9_gram28_run0Rows.map Grid.ofRows
private theorem box14881_9_gram28_run0_eq : (box14881_9_gram27_left.bind (run row14881Orientation.signs 32 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5b67596756375b253659292b032b094b7b295b05274b192b096b7b29595b375b39783b08380735073745375b853b8928587b395b354b392b3b093b983b07343b1)) = box14881_9_gram28_run0 := by decide +kernel

private def box14881_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram28_run0.bind (run row14881Orientation.signs 17 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5))).map Grid.toRows)
private def box14881_9_gram28_run32 : Option (Grid 12) := box14881_9_gram28_run32Rows.map Grid.ofRows
private theorem box14881_9_gram28_run32_eq : (box14881_9_gram28_run0.bind (run row14881Orientation.signs 17 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5)) = box14881_9_gram28_run32 := by decide +kernel

private theorem box14881_9_gram28_run : box14881_9_gram27_left.bind (run row14881Orientation.signs 49 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5b67596756375b253659292b032b094b7b295b05274b192b096b7b29595b375b39783b08380735073745375b853b8928587b395b354b392b3b093b983b07343b1) = box14881_9_gram28_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5b67596756375b253659292b032b094b7b295b05274b192b096b7b29595b375b39783b08380735073745375b853b8928587b395b354b392b3b093b983b07343b1 box14881_9_gram28_run0_eq (box14881_9_gram28_run32_eq)

def box14881_9_gram28 : Tree 12 := .close 49 0x726474b3426364537253436263426532643242b142b032b0213064a932b896b782b5b67596756375b253659292b032b094b7b295b05274b192b096b7b29595b375b39783b08380735073745375b853b8928587b395b354b392b3b093b983b07343b1
private theorem box14881_9_gram28_checked : box14881_9_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram28_run (by decide +kernel)

private def box14881_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram27_right.bind (run row14881Orientation.signs 32 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b25365926152b052605292b032b0218082b5b295519365735073b052408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_9_gram29_run0 : Option (Grid 12) := box14881_9_gram29_run0Rows.map Grid.ofRows
private theorem box14881_9_gram29_run0_eq : (box14881_9_gram27_right.bind (run row14881Orientation.signs 32 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b25365926152b052605292b032b0218082b5b295519365735073b052408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073)) = box14881_9_gram29_run0 := by decide +kernel

private def box14881_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram29_run0.bind (run row14881Orientation.signs 22 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b253))).map Grid.toRows)
private def box14881_9_gram29_run32 : Option (Grid 12) := box14881_9_gram29_run32Rows.map Grid.ofRows
private theorem box14881_9_gram29_run32_eq : (box14881_9_gram29_run0.bind (run row14881Orientation.signs 22 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b253)) = box14881_9_gram29_run32 := by decide +kernel

private theorem box14881_9_gram29_run : box14881_9_gram27_right.bind (run row14881Orientation.signs 54 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b25365926152b052605292b032b0218082b5b295519365735073b052408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073) = box14881_9_gram29_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b25365926152b052605292b032b0218082b5b295519365735073b052408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073 box14881_9_gram29_run0_eq (box14881_9_gram29_run32_eq)

def box14881_9_gram29 : Tree 12 := .close 54 0x217661b4b6537253653232b064806180218064a996b786b782b56375b653b253653294b032b094806375b25365926152b052605292b032b0218082b5b295519365735073b052408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073
private theorem box14881_9_gram29_checked : box14881_9_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram29_run (by decide +kernel)

def box14881_9_gram27 : Tree 12 := .split 2 0x54b151b3 3 11 (-88165320840772) box14881_9_gram28 box14881_9_gram29
private theorem box14881_9_gram27_checked : box14881_9_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram27_run box14881_9_gram27_left_eq box14881_9_gram27_right_eq box14881_9_gram28_checked box14881_9_gram29_checked

def box14881_9_gram23 : Tree 12 := .split 2 0xb093b983 1 11 (111015147577425) box14881_9_gram24 box14881_9_gram27
private theorem box14881_9_gram23_checked : box14881_9_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram23_run box14881_9_gram23_left_eq box14881_9_gram23_right_eq box14881_9_gram24_checked box14881_9_gram27_checked

def box14881_9_gram17 : Tree 12 := .split 0 0x0 3 11 (-95064827684129) box14881_9_gram18 box14881_9_gram23
private theorem box14881_9_gram17_checked : box14881_9_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram17_run box14881_9_gram17_left_eq box14881_9_gram17_right_eq box14881_9_gram18_checked box14881_9_gram23_checked

private theorem box14881_9_gram30_run : box14881_9_gram16_right.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram16_right :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram16_right

private def box14881_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram16_right 0 0 3 11 (-95064827684129) false).map Grid.toRows)
private def box14881_9_gram30_left : Option (Grid 12) := box14881_9_gram30_leftRows.map Grid.ofRows
private theorem box14881_9_gram30_left_eq : splitChild? row14881Orientation.signs box14881_9_gram16_right 0 0 3 11 (-95064827684129) false = box14881_9_gram30_left := by decide +kernel

private def box14881_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram16_right 0 0 3 11 (-95064827684129) true).map Grid.toRows)
private def box14881_9_gram30_right : Option (Grid 12) := box14881_9_gram30_rightRows.map Grid.ofRows
private theorem box14881_9_gram30_right_eq : splitChild? row14881Orientation.signs box14881_9_gram16_right 0 0 3 11 (-95064827684129) true = box14881_9_gram30_right := by decide +kernel

private def box14881_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram30_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram31_run0 : Option (Grid 12) := box14881_9_gram31_run0Rows.map Grid.ofRows
private theorem box14881_9_gram31_run0_eq : (box14881_9_gram30_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram31_run0 := by decide +kernel

private theorem box14881_9_gram31_run : box14881_9_gram30_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram31_run0 :=
  box14881_9_gram31_run0_eq

def box14881_9_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram31_checked : box14881_9_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram31_run (by decide +kernel)

private def box14881_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram30_right.bind (run row14881Orientation.signs 4 0x8073a59887b395b3))).map Grid.toRows)
private def box14881_9_gram32_run0 : Option (Grid 12) := box14881_9_gram32_run0Rows.map Grid.ofRows
private theorem box14881_9_gram32_run0_eq : (box14881_9_gram30_right.bind (run row14881Orientation.signs 4 0x8073a59887b395b3)) = box14881_9_gram32_run0 := by decide +kernel

private theorem box14881_9_gram32_run : box14881_9_gram30_right.bind (run row14881Orientation.signs 4 0x8073a59887b395b3) = box14881_9_gram32_run0 :=
  box14881_9_gram32_run0_eq

private def box14881_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram32_run0 0 0 1 11 (128672151537229) false).map Grid.toRows)
private def box14881_9_gram32_left : Option (Grid 12) := box14881_9_gram32_leftRows.map Grid.ofRows
private theorem box14881_9_gram32_left_eq : splitChild? row14881Orientation.signs box14881_9_gram32_run0 0 0 1 11 (128672151537229) false = box14881_9_gram32_left := by decide +kernel

private def box14881_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram32_run0 0 0 1 11 (128672151537229) true).map Grid.toRows)
private def box14881_9_gram32_right : Option (Grid 12) := box14881_9_gram32_rightRows.map Grid.ofRows
private theorem box14881_9_gram32_right_eq : splitChild? row14881Orientation.signs box14881_9_gram32_run0 0 0 1 11 (128672151537229) true = box14881_9_gram32_right := by decide +kernel

private theorem box14881_9_gram33_run : box14881_9_gram32_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram32_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram32_left

private def box14881_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram32_left 0 0 3 11 (-88165320840772) false).map Grid.toRows)
private def box14881_9_gram33_left : Option (Grid 12) := box14881_9_gram33_leftRows.map Grid.ofRows
private theorem box14881_9_gram33_left_eq : splitChild? row14881Orientation.signs box14881_9_gram32_left 0 0 3 11 (-88165320840772) false = box14881_9_gram33_left := by decide +kernel

private def box14881_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram32_left 0 0 3 11 (-88165320840772) true).map Grid.toRows)
private def box14881_9_gram33_right : Option (Grid 12) := box14881_9_gram33_rightRows.map Grid.ofRows
private theorem box14881_9_gram33_right_eq : splitChild? row14881Orientation.signs box14881_9_gram32_left 0 0 3 11 (-88165320840772) true = box14881_9_gram33_right := by decide +kernel

private def box14881_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram33_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram34_run0 : Option (Grid 12) := box14881_9_gram34_run0Rows.map Grid.ofRows
private theorem box14881_9_gram34_run0_eq : (box14881_9_gram33_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram34_run0 := by decide +kernel

private theorem box14881_9_gram34_run : box14881_9_gram33_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram34_run0 :=
  box14881_9_gram34_run0_eq

def box14881_9_gram34 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram34_checked : box14881_9_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram34_run (by decide +kernel)

private def box14881_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram33_right.bind (run row14881Orientation.signs 32 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795a395a295a394b2537253a543a59292b042b032b09480b295a39495b375b354b381939783807394b092b0948053b8928587b392b391b390b3b98343b140b1b031))).map Grid.toRows)
private def box14881_9_gram35_run0 : Option (Grid 12) := box14881_9_gram35_run0Rows.map Grid.ofRows
private theorem box14881_9_gram35_run0_eq : (box14881_9_gram33_right.bind (run row14881Orientation.signs 32 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795a395a295a394b2537253a543a59292b042b032b09480b295a39495b375b354b381939783807394b092b0948053b8928587b392b391b390b3b98343b140b1b031)) = box14881_9_gram35_run0 := by decide +kernel

private def box14881_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram35_run0.bind (run row14881Orientation.signs 14 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795))).map Grid.toRows)
private def box14881_9_gram35_run32 : Option (Grid 12) := box14881_9_gram35_run32Rows.map Grid.ofRows
private theorem box14881_9_gram35_run32_eq : (box14881_9_gram35_run0.bind (run row14881Orientation.signs 14 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795)) = box14881_9_gram35_run32 := by decide +kernel

private theorem box14881_9_gram35_run : box14881_9_gram33_right.bind (run row14881Orientation.signs 46 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795a395a295a394b2537253a543a59292b042b032b09480b295a39495b375b354b381939783807394b092b0948053b8928587b392b391b390b3b98343b140b1b031) = box14881_9_gram35_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795a395a295a394b2537253a543a59292b042b032b09480b295a39495b375b354b381939783807394b092b0948053b8928587b392b391b390b3b98343b140b1b031 box14881_9_gram35_run0_eq (box14881_9_gram35_run32_eq)

def box14881_9_gram35 : Tree 12 := .close 46 0xba53ba43a54343a2ba92a34242b192b032b0218042a9a27682b5a795a395a295a394b2537253a543a59292b042b032b09480b295a39495b375b354b381939783807394b092b0948053b8928587b392b391b390b3b98343b140b1b031
private theorem box14881_9_gram35_checked : box14881_9_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram35_run (by decide +kernel)

def box14881_9_gram33 : Tree 12 := .split 0 0x0 3 11 (-88165320840772) box14881_9_gram34 box14881_9_gram35
private theorem box14881_9_gram33_checked : box14881_9_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram33_run box14881_9_gram33_left_eq box14881_9_gram33_right_eq box14881_9_gram34_checked box14881_9_gram35_checked

private def box14881_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram32_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram36_run0 : Option (Grid 12) := box14881_9_gram36_run0Rows.map Grid.ofRows
private theorem box14881_9_gram36_run0_eq : (box14881_9_gram32_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram36_run0 := by decide +kernel

private theorem box14881_9_gram36_run : box14881_9_gram32_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram36_run0 :=
  box14881_9_gram36_run0_eq

def box14881_9_gram36 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram36_checked : box14881_9_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram36_run (by decide +kernel)

def box14881_9_gram32 : Tree 12 := .split 4 0x8073a59887b395b3 1 11 (128672151537229) box14881_9_gram33 box14881_9_gram36
private theorem box14881_9_gram32_checked : box14881_9_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram32_run box14881_9_gram32_left_eq box14881_9_gram32_right_eq box14881_9_gram33_checked box14881_9_gram36_checked

def box14881_9_gram30 : Tree 12 := .split 0 0x0 3 11 (-95064827684129) box14881_9_gram31 box14881_9_gram32
private theorem box14881_9_gram30_checked : box14881_9_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram30_run box14881_9_gram30_left_eq box14881_9_gram30_right_eq box14881_9_gram31_checked box14881_9_gram32_checked

def box14881_9_gram16 : Tree 12 := .split 0 0x0 1 11 (119843649557327) box14881_9_gram17 box14881_9_gram30
private theorem box14881_9_gram16_checked : box14881_9_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram16_run box14881_9_gram16_left_eq box14881_9_gram16_right_eq box14881_9_gram17_checked box14881_9_gram30_checked

private def box14881_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram15_right.bind (run row14881Orientation.signs 1 0xb397))).map Grid.toRows)
private def box14881_9_gram37_run0 : Option (Grid 12) := box14881_9_gram37_run0Rows.map Grid.ofRows
private theorem box14881_9_gram37_run0_eq : (box14881_9_gram15_right.bind (run row14881Orientation.signs 1 0xb397)) = box14881_9_gram37_run0 := by decide +kernel

private theorem box14881_9_gram37_run : box14881_9_gram15_right.bind (run row14881Orientation.signs 1 0xb397) = box14881_9_gram37_run0 :=
  box14881_9_gram37_run0_eq

private def box14881_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram37_run0 0 0 1 11 (119843649557327) false).map Grid.toRows)
private def box14881_9_gram37_left : Option (Grid 12) := box14881_9_gram37_leftRows.map Grid.ofRows
private theorem box14881_9_gram37_left_eq : splitChild? row14881Orientation.signs box14881_9_gram37_run0 0 0 1 11 (119843649557327) false = box14881_9_gram37_left := by decide +kernel

private def box14881_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram37_run0 0 0 1 11 (119843649557327) true).map Grid.toRows)
private def box14881_9_gram37_right : Option (Grid 12) := box14881_9_gram37_rightRows.map Grid.ofRows
private theorem box14881_9_gram37_right_eq : splitChild? row14881Orientation.signs box14881_9_gram37_run0 0 0 1 11 (119843649557327) true = box14881_9_gram37_right := by decide +kernel

private theorem box14881_9_gram38_run : box14881_9_gram37_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram37_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram37_left

private def box14881_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram37_left 0 0 3 11 (-70163125045848) false).map Grid.toRows)
private def box14881_9_gram38_left : Option (Grid 12) := box14881_9_gram38_leftRows.map Grid.ofRows
private theorem box14881_9_gram38_left_eq : splitChild? row14881Orientation.signs box14881_9_gram37_left 0 0 3 11 (-70163125045848) false = box14881_9_gram38_left := by decide +kernel

private def box14881_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram37_left 0 0 3 11 (-70163125045848) true).map Grid.toRows)
private def box14881_9_gram38_right : Option (Grid 12) := box14881_9_gram38_rightRows.map Grid.ofRows
private theorem box14881_9_gram38_right_eq : splitChild? row14881Orientation.signs box14881_9_gram37_left 0 0 3 11 (-70163125045848) true = box14881_9_gram38_right := by decide +kernel

private def box14881_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram38_left.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_9_gram39_run0 : Option (Grid 12) := box14881_9_gram39_run0Rows.map Grid.ofRows
private theorem box14881_9_gram39_run0_eq : (box14881_9_gram38_left.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_9_gram39_run0 := by decide +kernel

private theorem box14881_9_gram39_run : box14881_9_gram38_left.bind (run row14881Orientation.signs 1 0x87b3) = box14881_9_gram39_run0 :=
  box14881_9_gram39_run0_eq

private def box14881_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram39_run0 0 0 1 11 (111015147577425) false).map Grid.toRows)
private def box14881_9_gram39_left : Option (Grid 12) := box14881_9_gram39_leftRows.map Grid.ofRows
private theorem box14881_9_gram39_left_eq : splitChild? row14881Orientation.signs box14881_9_gram39_run0 0 0 1 11 (111015147577425) false = box14881_9_gram39_left := by decide +kernel

private def box14881_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram39_run0 0 0 1 11 (111015147577425) true).map Grid.toRows)
private def box14881_9_gram39_right : Option (Grid 12) := box14881_9_gram39_rightRows.map Grid.ofRows
private theorem box14881_9_gram39_right_eq : splitChild? row14881Orientation.signs box14881_9_gram39_run0 0 0 1 11 (111015147577425) true = box14881_9_gram39_right := by decide +kernel

private def box14881_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram39_left.bind (run row14881Orientation.signs 3 0x81b781b371b3))).map Grid.toRows)
private def box14881_9_gram40_run0 : Option (Grid 12) := box14881_9_gram40_run0Rows.map Grid.ofRows
private theorem box14881_9_gram40_run0_eq : (box14881_9_gram39_left.bind (run row14881Orientation.signs 3 0x81b781b371b3)) = box14881_9_gram40_run0 := by decide +kernel

private theorem box14881_9_gram40_run : box14881_9_gram39_left.bind (run row14881Orientation.signs 3 0x81b781b371b3) = box14881_9_gram40_run0 :=
  box14881_9_gram40_run0_eq

def box14881_9_gram40 : Tree 12 := .close 3 0x81b781b371b3
private theorem box14881_9_gram40_checked : box14881_9_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram40_run (by decide +kernel)

private theorem box14881_9_gram41_run : box14881_9_gram39_right.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram39_right :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram39_right

private def box14881_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram39_right 0 0 3 11 (-75714469521631) false).map Grid.toRows)
private def box14881_9_gram41_left : Option (Grid 12) := box14881_9_gram41_leftRows.map Grid.ofRows
private theorem box14881_9_gram41_left_eq : splitChild? row14881Orientation.signs box14881_9_gram39_right 0 0 3 11 (-75714469521631) false = box14881_9_gram41_left := by decide +kernel

private def box14881_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram39_right 0 0 3 11 (-75714469521631) true).map Grid.toRows)
private def box14881_9_gram41_right : Option (Grid 12) := box14881_9_gram41_rightRows.map Grid.ofRows
private theorem box14881_9_gram41_right_eq : splitChild? row14881Orientation.signs box14881_9_gram39_right 0 0 3 11 (-75714469521631) true = box14881_9_gram41_right := by decide +kernel

private def box14881_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram41_left.bind (run row14881Orientation.signs 32 0x64a996b794a696a4b653648064a996b786b76375b6536532603232b06375659292b096b7b25394b032b0b2956052b08192b06397b29595b375b397838073507353b8928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_9_gram42_run0 : Option (Grid 12) := box14881_9_gram42_run0Rows.map Grid.ofRows
private theorem box14881_9_gram42_run0_eq : (box14881_9_gram41_left.bind (run row14881Orientation.signs 32 0x64a996b794a696a4b653648064a996b786b76375b6536532603232b06375659292b096b7b25394b032b0b2956052b08192b06397b29595b375b397838073507353b8928587b395b392b3b093b983b073)) = box14881_9_gram42_run0 := by decide +kernel

private def box14881_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram42_run0.bind (run row14881Orientation.signs 8 0x64a996b794a696a4b653648064a996b7))).map Grid.toRows)
private def box14881_9_gram42_run32 : Option (Grid 12) := box14881_9_gram42_run32Rows.map Grid.ofRows
private theorem box14881_9_gram42_run32_eq : (box14881_9_gram42_run0.bind (run row14881Orientation.signs 8 0x64a996b794a696a4b653648064a996b7)) = box14881_9_gram42_run32 := by decide +kernel

private theorem box14881_9_gram42_run : box14881_9_gram41_left.bind (run row14881Orientation.signs 40 0x64a996b794a696a4b653648064a996b786b76375b6536532603232b06375659292b096b7b25394b032b0b2956052b08192b06397b29595b375b397838073507353b8928587b395b392b3b093b983b073) = box14881_9_gram42_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x64a996b794a696a4b653648064a996b786b76375b6536532603232b06375659292b096b7b25394b032b0b2956052b08192b06397b29595b375b397838073507353b8928587b395b392b3b093b983b073 box14881_9_gram42_run0_eq (box14881_9_gram42_run32_eq)

def box14881_9_gram42 : Tree 12 := .close 40 0x64a996b794a696a4b653648064a996b786b76375b6536532603232b06375659292b096b7b25394b032b0b2956052b08192b06397b29595b375b397838073507353b8928587b395b392b3b093b983b073
private theorem box14881_9_gram42_checked : box14881_9_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram42_run (by decide +kernel)

private def box14881_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram41_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b6326532648064a996b786b76375b63265326375b253659292b032b096b7b25332b0b295605294b092b06397b29595b375b35073b08153b8928597b387b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_9_gram43_run0 : Option (Grid 12) := box14881_9_gram43_run0Rows.map Grid.ofRows
private theorem box14881_9_gram43_run0_eq : (box14881_9_gram41_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b6326532648064a996b786b76375b63265326375b253659292b032b096b7b25332b0b295605294b092b06397b29595b375b35073b08153b8928597b387b395b392b3b093b983b073)) = box14881_9_gram43_run0 := by decide +kernel

private def box14881_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram43_run0.bind (run row14881Orientation.signs 11 0x864064a996b786b794a6b6759675b6326532648064a9))).map Grid.toRows)
private def box14881_9_gram43_run32 : Option (Grid 12) := box14881_9_gram43_run32Rows.map Grid.ofRows
private theorem box14881_9_gram43_run32_eq : (box14881_9_gram43_run0.bind (run row14881Orientation.signs 11 0x864064a996b786b794a6b6759675b6326532648064a9)) = box14881_9_gram43_run32 := by decide +kernel

private theorem box14881_9_gram43_run : box14881_9_gram41_right.bind (run row14881Orientation.signs 43 0x864064a996b786b794a6b6759675b6326532648064a996b786b76375b63265326375b253659292b032b096b7b25332b0b295605294b092b06397b29595b375b35073b08153b8928597b387b395b392b3b093b983b073) = box14881_9_gram43_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x864064a996b786b794a6b6759675b6326532648064a996b786b76375b63265326375b253659292b032b096b7b25332b0b295605294b092b06397b29595b375b35073b08153b8928597b387b395b392b3b093b983b073 box14881_9_gram43_run0_eq (box14881_9_gram43_run32_eq)

def box14881_9_gram43 : Tree 12 := .close 43 0x864064a996b786b794a6b6759675b6326532648064a996b786b76375b63265326375b253659292b032b096b7b25332b0b295605294b092b06397b29595b375b35073b08153b8928597b387b395b392b3b093b983b073
private theorem box14881_9_gram43_checked : box14881_9_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram43_run (by decide +kernel)

def box14881_9_gram41 : Tree 12 := .split 0 0x0 3 11 (-75714469521631) box14881_9_gram42 box14881_9_gram43
private theorem box14881_9_gram41_checked : box14881_9_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram41_run box14881_9_gram41_left_eq box14881_9_gram41_right_eq box14881_9_gram42_checked box14881_9_gram43_checked

def box14881_9_gram39 : Tree 12 := .split 1 0x87b3 1 11 (111015147577425) box14881_9_gram40 box14881_9_gram41
private theorem box14881_9_gram39_checked : box14881_9_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram39_run box14881_9_gram39_left_eq box14881_9_gram39_right_eq box14881_9_gram40_checked box14881_9_gram41_checked

private def box14881_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram38_right.bind (run row14881Orientation.signs 6 0xb931b39797b391b3b193b973))).map Grid.toRows)
private def box14881_9_gram44_run0 : Option (Grid 12) := box14881_9_gram44_run0Rows.map Grid.ofRows
private theorem box14881_9_gram44_run0_eq : (box14881_9_gram38_right.bind (run row14881Orientation.signs 6 0xb931b39797b391b3b193b973)) = box14881_9_gram44_run0 := by decide +kernel

private theorem box14881_9_gram44_run : box14881_9_gram38_right.bind (run row14881Orientation.signs 6 0xb931b39797b391b3b193b973) = box14881_9_gram44_run0 :=
  box14881_9_gram44_run0_eq

def box14881_9_gram44 : Tree 12 := .close 6 0xb931b39797b391b3b193b973
private theorem box14881_9_gram44_checked : box14881_9_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram44_run (by decide +kernel)

def box14881_9_gram38 : Tree 12 := .split 0 0x0 3 11 (-70163125045848) box14881_9_gram39 box14881_9_gram44
private theorem box14881_9_gram38_checked : box14881_9_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram38_run box14881_9_gram38_left_eq box14881_9_gram38_right_eq box14881_9_gram39_checked box14881_9_gram44_checked

private def box14881_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram37_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_9_gram45_run0 : Option (Grid 12) := box14881_9_gram45_run0Rows.map Grid.ofRows
private theorem box14881_9_gram45_run0_eq : (box14881_9_gram37_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_9_gram45_run0 := by decide +kernel

private theorem box14881_9_gram45_run : box14881_9_gram37_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_9_gram45_run0 :=
  box14881_9_gram45_run0_eq

private def box14881_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram45_run0 0 0 3 11 (-70163125045848) false).map Grid.toRows)
private def box14881_9_gram45_left : Option (Grid 12) := box14881_9_gram45_leftRows.map Grid.ofRows
private theorem box14881_9_gram45_left_eq : splitChild? row14881Orientation.signs box14881_9_gram45_run0 0 0 3 11 (-70163125045848) false = box14881_9_gram45_left := by decide +kernel

private def box14881_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram45_run0 0 0 3 11 (-70163125045848) true).map Grid.toRows)
private def box14881_9_gram45_right : Option (Grid 12) := box14881_9_gram45_rightRows.map Grid.ofRows
private theorem box14881_9_gram45_right_eq : splitChild? row14881Orientation.signs box14881_9_gram45_run0 0 0 3 11 (-70163125045848) true = box14881_9_gram45_right := by decide +kernel

private def box14881_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram45_left.bind (run row14881Orientation.signs 11 0x96b795b375b351b3978353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_9_gram46_run0 : Option (Grid 12) := box14881_9_gram46_run0Rows.map Grid.ofRows
private theorem box14881_9_gram46_run0_eq : (box14881_9_gram45_left.bind (run row14881Orientation.signs 11 0x96b795b375b351b3978353b8928587b395b392b3b983)) = box14881_9_gram46_run0 := by decide +kernel

private theorem box14881_9_gram46_run : box14881_9_gram45_left.bind (run row14881Orientation.signs 11 0x96b795b375b351b3978353b8928587b395b392b3b983) = box14881_9_gram46_run0 :=
  box14881_9_gram46_run0_eq

private def box14881_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram46_run0 0 0 1 11 (128672151537229) false).map Grid.toRows)
private def box14881_9_gram46_left : Option (Grid 12) := box14881_9_gram46_leftRows.map Grid.ofRows
private theorem box14881_9_gram46_left_eq : splitChild? row14881Orientation.signs box14881_9_gram46_run0 0 0 1 11 (128672151537229) false = box14881_9_gram46_left := by decide +kernel

private def box14881_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram46_run0 0 0 1 11 (128672151537229) true).map Grid.toRows)
private def box14881_9_gram46_right : Option (Grid 12) := box14881_9_gram46_rightRows.map Grid.ofRows
private theorem box14881_9_gram46_right_eq : splitChild? row14881Orientation.signs box14881_9_gram46_run0 0 0 1 11 (128672151537229) true = box14881_9_gram46_right := by decide +kernel

private def box14881_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram46_left.bind (run row14881Orientation.signs 2 0x74b154b1))).map Grid.toRows)
private def box14881_9_gram47_run0 : Option (Grid 12) := box14881_9_gram47_run0Rows.map Grid.ofRows
private theorem box14881_9_gram47_run0_eq : (box14881_9_gram46_left.bind (run row14881Orientation.signs 2 0x74b154b1)) = box14881_9_gram47_run0 := by decide +kernel

private theorem box14881_9_gram47_run : box14881_9_gram46_left.bind (run row14881Orientation.signs 2 0x74b154b1) = box14881_9_gram47_run0 :=
  box14881_9_gram47_run0_eq

private def box14881_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram47_run0 0 0 3 11 (-75714469521631) false).map Grid.toRows)
private def box14881_9_gram47_left : Option (Grid 12) := box14881_9_gram47_leftRows.map Grid.ofRows
private theorem box14881_9_gram47_left_eq : splitChild? row14881Orientation.signs box14881_9_gram47_run0 0 0 3 11 (-75714469521631) false = box14881_9_gram47_left := by decide +kernel

private def box14881_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram47_run0 0 0 3 11 (-75714469521631) true).map Grid.toRows)
private def box14881_9_gram47_right : Option (Grid 12) := box14881_9_gram47_rightRows.map Grid.ofRows
private theorem box14881_9_gram47_right_eq : splitChild? row14881Orientation.signs box14881_9_gram47_run0 0 0 3 11 (-75714469521631) true = box14881_9_gram47_right := by decide +kernel

private def box14881_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram47_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653232b064a99675637565326375b253659292b032b0b25394b032b0b29592b06397b29595b353b875b354b392b3b093b98343b1))).map Grid.toRows)
private def box14881_9_gram48_run0 : Option (Grid 12) := box14881_9_gram48_run0Rows.map Grid.ofRows
private theorem box14881_9_gram48_run0_eq : (box14881_9_gram47_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653232b064a99675637565326375b253659292b032b0b25394b032b0b29592b06397b29595b353b875b354b392b3b093b98343b1)) = box14881_9_gram48_run0 := by decide +kernel

private def box14881_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram48_run0.bind (run row14881Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box14881_9_gram48_run32 : Option (Grid 12) := box14881_9_gram48_run32Rows.map Grid.ofRows
private theorem box14881_9_gram48_run32_eq : (box14881_9_gram48_run0.bind (run row14881Orientation.signs 1 0x64a9)) = box14881_9_gram48_run32 := by decide +kernel

private theorem box14881_9_gram48_run : box14881_9_gram47_left.bind (run row14881Orientation.signs 33 0x64a996b794a6967596a4b6536453653232b064a99675637565326375b253659292b032b0b25394b032b0b29592b06397b29595b353b875b354b392b3b093b98343b1) = box14881_9_gram48_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x64a996b794a6967596a4b6536453653232b064a99675637565326375b253659292b032b0b25394b032b0b29592b06397b29595b353b875b354b392b3b093b98343b1 box14881_9_gram48_run0_eq (box14881_9_gram48_run32_eq)

def box14881_9_gram48 : Tree 12 := .close 33 0x64a996b794a6967596a4b6536453653232b064a99675637565326375b253659292b032b0b25394b032b0b29592b06397b29595b353b875b354b392b3b093b98343b1
private theorem box14881_9_gram48_checked : box14881_9_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram48_run (by decide +kernel)

private def box14881_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram47_right.bind (run row14881Orientation.signs 32 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b0648096b786b7b675b253b692659292b032b0b25342b032b0b295729592b0b295605292b06397b29595b375b397835073748194b053b8928587b395b392b3b093b983))).map Grid.toRows)
private def box14881_9_gram49_run0 : Option (Grid 12) := box14881_9_gram49_run0Rows.map Grid.ofRows
private theorem box14881_9_gram49_run0_eq : (box14881_9_gram47_right.bind (run row14881Orientation.signs 32 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b0648096b786b7b675b253b692659292b032b0b25342b032b0b295729592b0b295605292b06397b29595b375b397835073748194b053b8928587b395b392b3b093b983)) = box14881_9_gram49_run0 := by decide +kernel

private def box14881_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram49_run0.bind (run row14881Orientation.signs 32 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b06480))).map Grid.toRows)
private def box14881_9_gram49_run32 : Option (Grid 12) := box14881_9_gram49_run32Rows.map Grid.ofRows
private theorem box14881_9_gram49_run32_eq : (box14881_9_gram49_run0.bind (run row14881Orientation.signs 32 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b06480)) = box14881_9_gram49_run32 := by decide +kernel

private def box14881_9_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram49_run32.bind (run row14881Orientation.signs 8 0x864264b142b1b68184618261b6418641))).map Grid.toRows)
private def box14881_9_gram49_run64 : Option (Grid 12) := box14881_9_gram49_run64Rows.map Grid.ofRows
private theorem box14881_9_gram49_run64_eq : (box14881_9_gram49_run32.bind (run row14881Orientation.signs 8 0x864264b142b1b68184618261b6418641)) = box14881_9_gram49_run64 := by decide +kernel

private theorem box14881_9_gram49_run : box14881_9_gram47_right.bind (run row14881Orientation.signs 72 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b0648096b786b7b675b253b692659292b032b0b25342b032b0b295729592b0b295605292b06397b29595b375b397835073748194b053b8928587b395b392b3b093b983) = box14881_9_gram49_run64 :=
  run_from_eq row14881Orientation.signs 32 40 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b0648096b786b7b675b253b692659292b032b0b25342b032b0b295729592b0b295605292b06397b29595b375b397835073748194b053b8928587b395b392b3b093b983 box14881_9_gram49_run0_eq (run_from_eq row14881Orientation.signs 32 8 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b06480 box14881_9_gram49_run32_eq (box14881_9_gram49_run64_eq))

def box14881_9_gram49 : Tree 12 := .close 72 0x864264b142b1b68184618261b6418641648061802180864064a996b786b794a6427682b561b46084b6536532648064a996b786b7b67563756084b653653232b06375b25365326375659292b032b0648096b786b7b675b253b692659292b032b0b25342b032b0b295729592b0b295605292b06397b29595b375b397835073748194b053b8928587b395b392b3b093b983
private theorem box14881_9_gram49_checked : box14881_9_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram49_run (by decide +kernel)

def box14881_9_gram47 : Tree 12 := .split 2 0x74b154b1 3 11 (-75714469521631) box14881_9_gram48 box14881_9_gram49
private theorem box14881_9_gram47_checked : box14881_9_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram47_run box14881_9_gram47_left_eq box14881_9_gram47_right_eq box14881_9_gram48_checked box14881_9_gram49_checked

private def box14881_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram46_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653264a9967563756532637563b7b692b253659292b032b0b25332b0b25394b032b0b295408192b054b381b343b1b041b031))).map Grid.toRows)
private def box14881_9_gram50_run0 : Option (Grid 12) := box14881_9_gram50_run0Rows.map Grid.ofRows
private theorem box14881_9_gram50_run0_eq : (box14881_9_gram46_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653264a9967563756532637563b7b692b253659292b032b0b25332b0b25394b032b0b295408192b054b381b343b1b041b031)) = box14881_9_gram50_run0 := by decide +kernel

private theorem box14881_9_gram50_run : box14881_9_gram46_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653264a9967563756532637563b7b692b253659292b032b0b25332b0b25394b032b0b295408192b054b381b343b1b041b031) = box14881_9_gram50_run0 :=
  box14881_9_gram50_run0_eq

def box14881_9_gram50 : Tree 12 := .close 32 0x64a996b794a6967596a4b6536453653264a9967563756532637563b7b692b253659292b032b0b25332b0b25394b032b0b295408192b054b381b343b1b041b031
private theorem box14881_9_gram50_checked : box14881_9_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram50_run (by decide +kernel)

def box14881_9_gram46 : Tree 12 := .split 11 0x96b795b375b351b3978353b8928587b395b392b3b983 1 11 (128672151537229) box14881_9_gram47 box14881_9_gram50
private theorem box14881_9_gram46_checked : box14881_9_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram46_run box14881_9_gram46_left_eq box14881_9_gram46_right_eq box14881_9_gram47_checked box14881_9_gram50_checked

private def box14881_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram45_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675637587b35073b253b692659292b032b075b896b79783b25332b0b097b387b29587b395b392b392b09783b25395b853b7b3976397928597b387b395b3b083b973))).map Grid.toRows)
private def box14881_9_gram51_run0 : Option (Grid 12) := box14881_9_gram51_run0Rows.map Grid.ofRows
private theorem box14881_9_gram51_run0_eq : (box14881_9_gram45_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675637587b35073b253b692659292b032b075b896b79783b25332b0b097b387b29587b395b392b392b09783b25395b853b7b3976397928597b387b395b3b083b973)) = box14881_9_gram51_run0 := by decide +kernel

private def box14881_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram51_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675))).map Grid.toRows)
private def box14881_9_gram51_run32 : Option (Grid 12) := box14881_9_gram51_run32Rows.map Grid.ofRows
private theorem box14881_9_gram51_run32_eq : (box14881_9_gram51_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675)) = box14881_9_gram51_run32 := by decide +kernel

private def box14881_9_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram51_run32.bind (run row14881Orientation.signs 9 0x64a996b794a6b675967595b397839573b653))).map Grid.toRows)
private def box14881_9_gram51_run64 : Option (Grid 12) := box14881_9_gram51_run64Rows.map Grid.ofRows
private theorem box14881_9_gram51_run64_eq : (box14881_9_gram51_run32.bind (run row14881Orientation.signs 9 0x64a996b794a6b675967595b397839573b653)) = box14881_9_gram51_run64 := by decide +kernel

private theorem box14881_9_gram51_run : box14881_9_gram45_right.bind (run row14881Orientation.signs 73 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675637587b35073b253b692659292b032b075b896b79783b25332b0b097b387b29587b395b392b392b09783b25395b853b7b3976397928597b387b395b3b083b973) = box14881_9_gram51_run64 :=
  run_from_eq row14881Orientation.signs 32 41 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675637587b35073b253b692659292b032b075b896b79783b25332b0b097b387b29587b395b392b392b09783b25395b853b7b3976397928597b387b395b3b083b973 box14881_9_gram51_run0_eq (run_from_eq row14881Orientation.signs 32 9 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675 box14881_9_gram51_run32_eq (box14881_9_gram51_run64_eq))

def box14881_9_gram51 : Tree 12 := .close 73 0x64a996b794a6b675967595b397839573b653653294b032b0648064a975b853b896b786b7b097b387b67596756375608487b395b397839573b653b2536052653294b032b0648075b853b886b7b097b387b675637587b35073b253b692659292b032b075b896b79783b25332b0b097b387b29587b395b392b392b09783b25395b853b7b3976397928597b387b395b3b083b973
private theorem box14881_9_gram51_checked : box14881_9_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram51_run (by decide +kernel)

def box14881_9_gram45 : Tree 12 := .split 1 0xb041 3 11 (-70163125045848) box14881_9_gram46 box14881_9_gram51
private theorem box14881_9_gram45_checked : box14881_9_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram45_run box14881_9_gram45_left_eq box14881_9_gram45_right_eq box14881_9_gram46_checked box14881_9_gram51_checked

def box14881_9_gram37 : Tree 12 := .split 1 0xb397 1 11 (119843649557327) box14881_9_gram38 box14881_9_gram45
private theorem box14881_9_gram37_checked : box14881_9_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram37_run box14881_9_gram37_left_eq box14881_9_gram37_right_eq box14881_9_gram38_checked box14881_9_gram45_checked

def box14881_9_gram15 : Tree 12 := .split 0 0x0 3 11 (-81265813997414) box14881_9_gram16 box14881_9_gram37
private theorem box14881_9_gram15_checked : box14881_9_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram15_run box14881_9_gram15_left_eq box14881_9_gram15_right_eq box14881_9_gram16_checked box14881_9_gram37_checked

private def box14881_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram14_right.bind (run row14881Orientation.signs 2 0xb397b041))).map Grid.toRows)
private def box14881_9_gram52_run0 : Option (Grid 12) := box14881_9_gram52_run0Rows.map Grid.ofRows
private theorem box14881_9_gram52_run0_eq : (box14881_9_gram14_right.bind (run row14881Orientation.signs 2 0xb397b041)) = box14881_9_gram52_run0 := by decide +kernel

private theorem box14881_9_gram52_run : box14881_9_gram14_right.bind (run row14881Orientation.signs 2 0xb397b041) = box14881_9_gram52_run0 :=
  box14881_9_gram52_run0_eq

private def box14881_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram52_run0 0 0 3 11 (-83400110818403) false).map Grid.toRows)
private def box14881_9_gram52_left : Option (Grid 12) := box14881_9_gram52_leftRows.map Grid.ofRows
private theorem box14881_9_gram52_left_eq : splitChild? row14881Orientation.signs box14881_9_gram52_run0 0 0 3 11 (-83400110818403) false = box14881_9_gram52_left := by decide +kernel

private def box14881_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram52_run0 0 0 3 11 (-83400110818403) true).map Grid.toRows)
private def box14881_9_gram52_right : Option (Grid 12) := box14881_9_gram52_rightRows.map Grid.ofRows
private theorem box14881_9_gram52_right_eq : splitChild? row14881Orientation.signs box14881_9_gram52_run0 0 0 3 11 (-83400110818403) true = box14881_9_gram52_right := by decide +kernel

private def box14881_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram52_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram53_run0 : Option (Grid 12) := box14881_9_gram53_run0Rows.map Grid.ofRows
private theorem box14881_9_gram53_run0_eq : (box14881_9_gram52_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram53_run0 := by decide +kernel

private theorem box14881_9_gram53_run : box14881_9_gram52_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram53_run0 :=
  box14881_9_gram53_run0_eq

def box14881_9_gram53 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram53_checked : box14881_9_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram53_run (by decide +kernel)

private def box14881_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram52_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973))).map Grid.toRows)
private def box14881_9_gram54_run0 : Option (Grid 12) := box14881_9_gram54_run0Rows.map Grid.ofRows
private theorem box14881_9_gram54_run0_eq : (box14881_9_gram52_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973)) = box14881_9_gram54_run0 := by decide +kernel

private theorem box14881_9_gram54_run : box14881_9_gram52_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973) = box14881_9_gram54_run0 :=
  box14881_9_gram54_run0_eq

private def box14881_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram54_run0 0 0 3 11 (-70904757943335) false).map Grid.toRows)
private def box14881_9_gram54_left : Option (Grid 12) := box14881_9_gram54_leftRows.map Grid.ofRows
private theorem box14881_9_gram54_left_eq : splitChild? row14881Orientation.signs box14881_9_gram54_run0 0 0 3 11 (-70904757943335) false = box14881_9_gram54_left := by decide +kernel

private def box14881_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram54_run0 0 0 3 11 (-70904757943335) true).map Grid.toRows)
private def box14881_9_gram54_right : Option (Grid 12) := box14881_9_gram54_rightRows.map Grid.ofRows
private theorem box14881_9_gram54_right_eq : splitChild? row14881Orientation.signs box14881_9_gram54_run0 0 0 3 11 (-70904757943335) true = box14881_9_gram54_right := by decide +kernel

private def box14881_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram54_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_9_gram55_run0 : Option (Grid 12) := box14881_9_gram55_run0Rows.map Grid.ofRows
private theorem box14881_9_gram55_run0_eq : (box14881_9_gram54_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_9_gram55_run0 := by decide +kernel

private theorem box14881_9_gram55_run : box14881_9_gram54_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_9_gram55_run0 :=
  box14881_9_gram55_run0_eq

def box14881_9_gram55 : Tree 12 := .close 1 0xb031
private theorem box14881_9_gram55_checked : box14881_9_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram55_run (by decide +kernel)

private def box14881_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram54_right.bind (run row14881Orientation.signs 32 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b032b096b786b7b3976397b295b67587b395b392b381b371b3b193978391836582b03192b075b886b753b7b697b397b097b29597b387b395b392b381b3b193b973))).map Grid.toRows)
private def box14881_9_gram56_run0 : Option (Grid 12) := box14881_9_gram56_run0Rows.map Grid.ofRows
private theorem box14881_9_gram56_run0_eq : (box14881_9_gram54_right.bind (run row14881Orientation.signs 32 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b032b096b786b7b3976397b295b67587b395b392b381b371b3b193978391836582b03192b075b886b753b7b697b397b097b29597b387b395b392b381b3b193b973)) = box14881_9_gram56_run0 := by decide +kernel

private def box14881_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram56_run0.bind (run row14881Orientation.signs 32 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b0))).map Grid.toRows)
private def box14881_9_gram56_run32 : Option (Grid 12) := box14881_9_gram56_run32Rows.map Grid.ofRows
private theorem box14881_9_gram56_run32_eq : (box14881_9_gram56_run0.bind (run row14881Orientation.signs 32 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b0)) = box14881_9_gram56_run32 := by decide +kernel

private def box14881_9_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram56_run32.bind (run row14881Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box14881_9_gram56_run64 : Option (Grid 12) := box14881_9_gram56_run64Rows.map Grid.ofRows
private theorem box14881_9_gram56_run64_eq : (box14881_9_gram56_run32.bind (run row14881Orientation.signs 1 0x64a9)) = box14881_9_gram56_run64 := by decide +kernel

private theorem box14881_9_gram56_run : box14881_9_gram54_right.bind (run row14881Orientation.signs 65 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b032b096b786b7b3976397b295b67587b395b392b381b371b3b193978391836582b03192b075b886b753b7b697b397b097b29597b387b395b392b381b3b193b973) = box14881_9_gram56_run64 :=
  run_from_eq row14881Orientation.signs 32 33 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b032b096b786b7b3976397b295b67587b395b392b381b371b3b193978391836582b03192b075b886b753b7b697b397b097b29597b387b395b392b381b3b193b973 box14881_9_gram56_run0_eq (run_from_eq row14881Orientation.signs 32 1 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b0 box14881_9_gram56_run32_eq (box14881_9_gram56_run64_eq))

def box14881_9_gram56 : Tree 12 := .close 65 0x64a996b794b794a6b6759675647595b374b354b397839573653243b132b0648075b896b786b7b397b6756375608487b3b19397839183b253659274814081b03192b032b096b786b7b3976397b295b67587b395b392b381b371b3b193978391836582b03192b075b886b753b7b697b397b097b29597b387b395b392b381b3b193b973
private theorem box14881_9_gram56_checked : box14881_9_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram56_run (by decide +kernel)

def box14881_9_gram54 : Tree 12 := .split 9 0x92b053b8b397b0979783928587b395b3b973 3 11 (-70904757943335) box14881_9_gram55 box14881_9_gram56
private theorem box14881_9_gram54_checked : box14881_9_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram54_run box14881_9_gram54_left_eq box14881_9_gram54_right_eq box14881_9_gram55_checked box14881_9_gram56_checked

def box14881_9_gram52 : Tree 12 := .split 2 0xb397b041 3 11 (-83400110818403) box14881_9_gram53 box14881_9_gram54
private theorem box14881_9_gram52_checked : box14881_9_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram52_run box14881_9_gram52_left_eq box14881_9_gram52_right_eq box14881_9_gram53_checked box14881_9_gram54_checked

def box14881_9_gram14 : Tree 12 := .split 0 0x0 1 11 (137500653517131) box14881_9_gram15 box14881_9_gram52
private theorem box14881_9_gram14_checked : box14881_9_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram14_run box14881_9_gram14_left_eq box14881_9_gram14_right_eq box14881_9_gram15_checked box14881_9_gram52_checked

def box14881_9_gram12 : Tree 12 := .split 0 0x0 3 11 (-108863841370843) box14881_9_gram13 box14881_9_gram14
theorem box14881_9_gram12_checked : box14881_9_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram12_run box14881_9_gram12_left_eq box14881_9_gram12_right_eq box14881_9_gram13_checked box14881_9_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
