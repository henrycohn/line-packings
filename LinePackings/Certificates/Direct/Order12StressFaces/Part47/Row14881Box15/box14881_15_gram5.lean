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
private theorem box14881_15_gram5_run : box14881_15_gram4_left.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram4_left :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram4_left

private def box14881_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram4_left 0 0 3 11 (-96508508202769) false).map Grid.toRows)
private def box14881_15_gram5_left : Option (Grid 12) := box14881_15_gram5_leftRows.map Grid.ofRows
private theorem box14881_15_gram5_left_eq : splitChild? row14881Orientation.signs box14881_15_gram4_left 0 0 3 11 (-96508508202769) false = box14881_15_gram5_left := by decide +kernel

private def box14881_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram4_left 0 0 3 11 (-96508508202769) true).map Grid.toRows)
private def box14881_15_gram5_right : Option (Grid 12) := box14881_15_gram5_rightRows.map Grid.ofRows
private theorem box14881_15_gram5_right_eq : splitChild? row14881Orientation.signs box14881_15_gram4_left 0 0 3 11 (-96508508202769) true = box14881_15_gram5_right := by decide +kernel

private def box14881_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram5_left.bind (run row14881Orientation.signs 2 0x5183b983))).map Grid.toRows)
private def box14881_15_gram6_run0 : Option (Grid 12) := box14881_15_gram6_run0Rows.map Grid.ofRows
private theorem box14881_15_gram6_run0_eq : (box14881_15_gram5_left.bind (run row14881Orientation.signs 2 0x5183b983)) = box14881_15_gram6_run0 := by decide +kernel

private theorem box14881_15_gram6_run : box14881_15_gram5_left.bind (run row14881Orientation.signs 2 0x5183b983) = box14881_15_gram6_run0 :=
  box14881_15_gram6_run0_eq

private def box14881_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram6_run0 0 0 1 11 (65249756082531) false).map Grid.toRows)
private def box14881_15_gram6_left : Option (Grid 12) := box14881_15_gram6_leftRows.map Grid.ofRows
private theorem box14881_15_gram6_left_eq : splitChild? row14881Orientation.signs box14881_15_gram6_run0 0 0 1 11 (65249756082531) false = box14881_15_gram6_left := by decide +kernel

private def box14881_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram6_run0 0 0 1 11 (65249756082531) true).map Grid.toRows)
private def box14881_15_gram6_right : Option (Grid 12) := box14881_15_gram6_rightRows.map Grid.ofRows
private theorem box14881_15_gram6_right_eq : splitChild? row14881Orientation.signs box14881_15_gram6_run0 0 0 1 11 (65249756082531) true = box14881_15_gram6_right := by decide +kernel

private def box14881_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram6_left.bind (run row14881Orientation.signs 22 0x20b882b58073b253b052b08132b03270b250723053b850b8b097b387709397838173807350b287b1b081b041))).map Grid.toRows)
private def box14881_15_gram7_run0 : Option (Grid 12) := box14881_15_gram7_run0Rows.map Grid.ofRows
private theorem box14881_15_gram7_run0_eq : (box14881_15_gram6_left.bind (run row14881Orientation.signs 22 0x20b882b58073b253b052b08132b03270b250723053b850b8b097b387709397838173807350b287b1b081b041)) = box14881_15_gram7_run0 := by decide +kernel

private theorem box14881_15_gram7_run : box14881_15_gram6_left.bind (run row14881Orientation.signs 22 0x20b882b58073b253b052b08132b03270b250723053b850b8b097b387709397838173807350b287b1b081b041) = box14881_15_gram7_run0 :=
  box14881_15_gram7_run0_eq

def box14881_15_gram7 : Tree 12 := .close 22 0x20b882b58073b253b052b08132b03270b250723053b850b8b097b387709397838173807350b287b1b081b041
private theorem box14881_15_gram7_checked : box14881_15_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram7_run (by decide +kernel)

private theorem box14881_15_gram8_run : box14881_15_gram6_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram6_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram6_right

private def box14881_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram6_right 0 0 3 11 (-115373566443881) false).map Grid.toRows)
private def box14881_15_gram8_left : Option (Grid 12) := box14881_15_gram8_leftRows.map Grid.ofRows
private theorem box14881_15_gram8_left_eq : splitChild? row14881Orientation.signs box14881_15_gram6_right 0 0 3 11 (-115373566443881) false = box14881_15_gram8_left := by decide +kernel

private def box14881_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram6_right 0 0 3 11 (-115373566443881) true).map Grid.toRows)
private def box14881_15_gram8_right : Option (Grid 12) := box14881_15_gram8_rightRows.map Grid.ofRows
private theorem box14881_15_gram8_right_eq : splitChild? row14881Orientation.signs box14881_15_gram6_right 0 0 3 11 (-115373566443881) true = box14881_15_gram8_right := by decide +kernel

private def box14881_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram8_left.bind (run row14881Orientation.signs 19 0x21303210b05221303210639795b3978381738073507321b075b853b896b787b3b093b983b073))).map Grid.toRows)
private def box14881_15_gram9_run0 : Option (Grid 12) := box14881_15_gram9_run0Rows.map Grid.ofRows
private theorem box14881_15_gram9_run0_eq : (box14881_15_gram8_left.bind (run row14881Orientation.signs 19 0x21303210b05221303210639795b3978381738073507321b075b853b896b787b3b093b983b073)) = box14881_15_gram9_run0 := by decide +kernel

private theorem box14881_15_gram9_run : box14881_15_gram8_left.bind (run row14881Orientation.signs 19 0x21303210b05221303210639795b3978381738073507321b075b853b896b787b3b093b983b073) = box14881_15_gram9_run0 :=
  box14881_15_gram9_run0_eq

private def box14881_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram9_run0 0 0 1 11 (82936448146995) false).map Grid.toRows)
private def box14881_15_gram9_left : Option (Grid 12) := box14881_15_gram9_leftRows.map Grid.ofRows
private theorem box14881_15_gram9_left_eq : splitChild? row14881Orientation.signs box14881_15_gram9_run0 0 0 1 11 (82936448146995) false = box14881_15_gram9_left := by decide +kernel

private def box14881_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram9_run0 0 0 1 11 (82936448146995) true).map Grid.toRows)
private def box14881_15_gram9_right : Option (Grid 12) := box14881_15_gram9_rightRows.map Grid.ofRows
private theorem box14881_15_gram9_right_eq : splitChild? row14881Orientation.signs box14881_15_gram9_run0 0 0 1 11 (82936448146995) true = box14881_15_gram9_right := by decide +kernel

private def box14881_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram9_left.bind (run row14881Orientation.signs 17 0x321032b821b882b5b28582b1b281213032b821b882b5b25332b0b253b25050b2b081))).map Grid.toRows)
private def box14881_15_gram10_run0 : Option (Grid 12) := box14881_15_gram10_run0Rows.map Grid.ofRows
private theorem box14881_15_gram10_run0_eq : (box14881_15_gram9_left.bind (run row14881Orientation.signs 17 0x321032b821b882b5b28582b1b281213032b821b882b5b25332b0b253b25050b2b081)) = box14881_15_gram10_run0 := by decide +kernel

private theorem box14881_15_gram10_run : box14881_15_gram9_left.bind (run row14881Orientation.signs 17 0x321032b821b882b5b28582b1b281213032b821b882b5b25332b0b253b25050b2b081) = box14881_15_gram10_run0 :=
  box14881_15_gram10_run0_eq

def box14881_15_gram10 : Tree 12 := .close 17 0x321032b821b882b5b28582b1b281213032b821b882b5b25332b0b253b25050b2b081
private theorem box14881_15_gram10_checked : box14881_15_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram10_run (by decide +kernel)

private def box14881_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram9_right.bind (run row14881Orientation.signs 32 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1b32194b092b082b02130321032b882b5b2856375b082653282b032b02130321032b882b5b285659292b082b042b0218082b592b3b25394809230321040b121b0))).map Grid.toRows)
private def box14881_15_gram11_run0 : Option (Grid 12) := box14881_15_gram11_run0Rows.map Grid.ofRows
private theorem box14881_15_gram11_run0_eq : (box14881_15_gram9_right.bind (run row14881Orientation.signs 32 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1b32194b092b082b02130321032b882b5b2856375b082653282b032b02130321032b882b5b285659292b082b042b0218082b592b3b25394809230321040b121b0)) = box14881_15_gram11_run0 := by decide +kernel

private def box14881_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram11_run0.bind (run row14881Orientation.signs 32 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1))).map Grid.toRows)
private def box14881_15_gram11_run32 : Option (Grid 12) := box14881_15_gram11_run32Rows.map Grid.ofRows
private theorem box14881_15_gram11_run32_eq : (box14881_15_gram11_run0.bind (run row14881Orientation.signs 32 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1)) = box14881_15_gram11_run32 := by decide +kernel

private def box14881_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram11_run32.bind (run row14881Orientation.signs 9 0x9276967596a495b375b392b3b98397837253))).map Grid.toRows)
private def box14881_15_gram11_run64 : Option (Grid 12) := box14881_15_gram11_run64Rows.map Grid.ofRows
private theorem box14881_15_gram11_run64_eq : (box14881_15_gram11_run32.bind (run row14881Orientation.signs 9 0x9276967596a495b375b392b3b98397837253)) = box14881_15_gram11_run64 := by decide +kernel

private theorem box14881_15_gram11_run : box14881_15_gram9_right.bind (run row14881Orientation.signs 73 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1b32194b092b082b02130321032b882b5b2856375b082653282b032b02130321032b882b5b285659292b082b042b0218082b592b3b25394809230321040b121b0) = box14881_15_gram11_run64 :=
  run_from_eq row14881Orientation.signs 32 41 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1b32194b092b082b02130321032b882b5b2856375b082653282b032b02130321032b882b5b285659292b082b042b0218082b592b3b25394809230321040b121b0 box14881_15_gram11_run0_eq (run_from_eq row14881Orientation.signs 32 9 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1 box14881_15_gram11_run32_eq (box14881_15_gram11_run64_eq))

def box14881_15_gram11 : Tree 12 := .close 73 0x9276967596a495b375b392b3b983978372536532643242b1b32194b042b032b021b02130321072b964a975b853b832b896b782b5b2859675637587b395b375b392b390b3b983b083b65343b2b082653242b1b32194b092b082b02130321032b882b5b2856375b082653282b032b02130321032b882b5b285659292b082b042b0218082b592b3b25394809230321040b121b0
private theorem box14881_15_gram11_checked : box14881_15_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram11_run (by decide +kernel)

def box14881_15_gram9 : Tree 12 := .split 19 0x21303210b05221303210639795b3978381738073507321b075b853b896b787b3b093b983b073 1 11 (82936448146995) box14881_15_gram10 box14881_15_gram11
private theorem box14881_15_gram9_checked : box14881_15_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram9_run box14881_15_gram9_left_eq box14881_15_gram9_right_eq box14881_15_gram10_checked box14881_15_gram11_checked

private def box14881_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram8_right.bind (run row14881Orientation.signs 11 0x51939173b081b09795b370939783807353b887b3b983))).map Grid.toRows)
private def box14881_15_gram12_run0 : Option (Grid 12) := box14881_15_gram12_run0Rows.map Grid.ofRows
private theorem box14881_15_gram12_run0_eq : (box14881_15_gram8_right.bind (run row14881Orientation.signs 11 0x51939173b081b09795b370939783807353b887b3b983)) = box14881_15_gram12_run0 := by decide +kernel

private theorem box14881_15_gram12_run : box14881_15_gram8_right.bind (run row14881Orientation.signs 11 0x51939173b081b09795b370939783807353b887b3b983) = box14881_15_gram12_run0 :=
  box14881_15_gram12_run0_eq

private def box14881_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram12_run0 0 0 1 11 (82936448146995) false).map Grid.toRows)
private def box14881_15_gram12_left : Option (Grid 12) := box14881_15_gram12_leftRows.map Grid.ofRows
private theorem box14881_15_gram12_left_eq : splitChild? row14881Orientation.signs box14881_15_gram12_run0 0 0 1 11 (82936448146995) false = box14881_15_gram12_left := by decide +kernel

private def box14881_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram12_run0 0 0 1 11 (82936448146995) true).map Grid.toRows)
private def box14881_15_gram12_right : Option (Grid 12) := box14881_15_gram12_rightRows.map Grid.ofRows
private theorem box14881_15_gram12_right_eq : splitChild? row14881Orientation.signs box14881_15_gram12_run0 0 0 1 11 (82936448146995) true = box14881_15_gram12_right := by decide +kernel

private def box14881_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram12_left.bind (run row14881Orientation.signs 32 0xb052503232b1b2312130321032b821b882b5b28582b1218082b5b25332b0b253b052b081321021b5819391735073215075b851b850b89783807350b287b1b081))).map Grid.toRows)
private def box14881_15_gram13_run0 : Option (Grid 12) := box14881_15_gram13_run0Rows.map Grid.ofRows
private theorem box14881_15_gram13_run0_eq : (box14881_15_gram12_left.bind (run row14881Orientation.signs 32 0xb052503232b1b2312130321032b821b882b5b28582b1218082b5b25332b0b253b052b081321021b5819391735073215075b851b850b89783807350b287b1b081)) = box14881_15_gram13_run0 := by decide +kernel

private theorem box14881_15_gram13_run : box14881_15_gram12_left.bind (run row14881Orientation.signs 32 0xb052503232b1b2312130321032b821b882b5b28582b1218082b5b25332b0b253b052b081321021b5819391735073215075b851b850b89783807350b287b1b081) = box14881_15_gram13_run0 :=
  box14881_15_gram13_run0_eq

def box14881_15_gram13 : Tree 12 := .close 32 0xb052503232b1b2312130321032b821b882b5b28582b1218082b5b25332b0b253b052b081321021b5819391735073215075b851b850b89783807350b287b1b081
private theorem box14881_15_gram13_checked : box14881_15_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram13_run (by decide +kernel)

private def box14881_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram12_right.bind (run row14881Orientation.signs 6 0x2130321021303210213021b0))).map Grid.toRows)
private def box14881_15_gram14_run0 : Option (Grid 12) := box14881_15_gram14_run0Rows.map Grid.ofRows
private theorem box14881_15_gram14_run0_eq : (box14881_15_gram12_right.bind (run row14881Orientation.signs 6 0x2130321021303210213021b0)) = box14881_15_gram14_run0 := by decide +kernel

private theorem box14881_15_gram14_run : box14881_15_gram12_right.bind (run row14881Orientation.signs 6 0x2130321021303210213021b0) = box14881_15_gram14_run0 :=
  box14881_15_gram14_run0_eq

private def box14881_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram14_run0 0 0 3 11 (-105941037323325) false).map Grid.toRows)
private def box14881_15_gram14_left : Option (Grid 12) := box14881_15_gram14_leftRows.map Grid.ofRows
private theorem box14881_15_gram14_left_eq : splitChild? row14881Orientation.signs box14881_15_gram14_run0 0 0 3 11 (-105941037323325) false = box14881_15_gram14_left := by decide +kernel

private def box14881_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram14_run0 0 0 3 11 (-105941037323325) true).map Grid.toRows)
private def box14881_15_gram14_right : Option (Grid 12) := box14881_15_gram14_rightRows.map Grid.ofRows
private theorem box14881_15_gram14_right_eq : splitChild? row14881Orientation.signs box14881_15_gram14_run0 0 0 3 11 (-105941037323325) true = box14881_15_gram14_right := by decide +kernel

private def box14881_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram14_left.bind (run row14881Orientation.signs 32 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0213032b882b56375b253659292b032b0b253b052321096b79783b0838073507321b075b853b86397928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_15_gram15_run0 : Option (Grid 12) := box14881_15_gram15_run0Rows.map Grid.ofRows
private theorem box14881_15_gram15_run0_eq : (box14881_15_gram14_left.bind (run row14881Orientation.signs 32 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0213032b882b56375b253659292b032b0b253b052321096b79783b0838073507321b075b853b86397928587b395b392b3b093b983b07343b1)) = box14881_15_gram15_run0 := by decide +kernel

private def box14881_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram15_run0.bind (run row14881Orientation.signs 19 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b1))).map Grid.toRows)
private def box14881_15_gram15_run32 : Option (Grid 12) := box14881_15_gram15_run32Rows.map Grid.ofRows
private theorem box14881_15_gram15_run32_eq : (box14881_15_gram15_run0.bind (run row14881Orientation.signs 19 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b1)) = box14881_15_gram15_run32 := by decide +kernel

private theorem box14881_15_gram15_run : box14881_15_gram14_left.bind (run row14881Orientation.signs 51 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0213032b882b56375b253659292b032b0b253b052321096b79783b0838073507321b075b853b86397928587b395b392b3b093b983b07343b1) = box14881_15_gram15_run32 :=
  run_from_eq row14881Orientation.signs 32 19 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0213032b882b56375b253659292b032b0b253b052321096b79783b0838073507321b075b853b86397928587b395b392b3b093b983b07343b1 box14881_15_gram15_run0_eq (box14881_15_gram15_run32_eq)

def box14881_15_gram15 : Tree 12 := .close 51 0x643242b14321213064a942a932b896b794a6a29682b59675637592b3b653b2536532643242b194b092b042b032b0213032b882b56375b253659292b032b0b253b052321096b79783b0838073507321b075b853b86397928587b395b392b3b093b983b07343b1
private theorem box14881_15_gram15_checked : box14881_15_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram15_run (by decide +kernel)

private def box14881_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram14_right.bind (run row14881Orientation.signs 32 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b042b032b021b0948090b3b253b052b08140813210b29581939173507392712130321072b996b7639795b375b39783807321b053b8928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_15_gram16_run0 : Option (Grid 12) := box14881_15_gram16_run0Rows.map Grid.ofRows
private theorem box14881_15_gram16_run0_eq : (box14881_15_gram14_right.bind (run row14881Orientation.signs 32 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b042b032b021b0948090b3b253b052b08140813210b29581939173507392712130321072b996b7639795b375b39783807321b053b8928587b395b392b3b983b073)) = box14881_15_gram16_run0 := by decide +kernel

private def box14881_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram16_run0.bind (run row14881Orientation.signs 32 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b0))).map Grid.toRows)
private def box14881_15_gram16_run32 : Option (Grid 12) := box14881_15_gram16_run32Rows.map Grid.ofRows
private theorem box14881_15_gram16_run32_eq : (box14881_15_gram16_run0.bind (run row14881Orientation.signs 32 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b0)) = box14881_15_gram16_run32 := by decide +kernel

private def box14881_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram16_run32.bind (run row14881Orientation.signs 25 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432))).map Grid.toRows)
private def box14881_15_gram16_run64 : Option (Grid 12) := box14881_15_gram16_run64Rows.map Grid.ofRows
private theorem box14881_15_gram16_run64_eq : (box14881_15_gram16_run32.bind (run row14881Orientation.signs 25 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432)) = box14881_15_gram16_run64 := by decide +kernel

private theorem box14881_15_gram16_run : box14881_15_gram14_right.bind (run row14881Orientation.signs 89 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b042b032b021b0948090b3b253b052b08140813210b29581939173507392712130321072b996b7639795b375b39783807321b053b8928587b395b392b3b983b073) = box14881_15_gram16_run64 :=
  run_from_eq row14881Orientation.signs 32 57 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b042b032b021b0948090b3b253b052b08140813210b29581939173507392712130321072b996b7639795b375b39783807321b053b8928587b395b392b3b983b073 box14881_15_gram16_run0_eq (run_from_eq row14881Orientation.signs 32 25 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b0 box14881_15_gram16_run32_eq (box14881_15_gram16_run64_eq))

def box14881_15_gram16 : Tree 12 := .close 89 0x2164426321636143436263426432613242b1436132b0218064a932b896b794a682b5637561b44263b653b25343b265326432613242b132b0218064a932b896b782b563756175b653b25343b2653242b132b0218082b56375b2536592615292b032b0218096b782b5b675b253659294b092b042b032b021b0948090b3b253b052b08140813210b29581939173507392712130321072b996b7639795b375b39783807321b053b8928587b395b392b3b983b073
private theorem box14881_15_gram16_checked : box14881_15_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram16_run (by decide +kernel)

def box14881_15_gram14 : Tree 12 := .split 6 0x2130321021303210213021b0 3 11 (-105941037323325) box14881_15_gram15 box14881_15_gram16
private theorem box14881_15_gram14_checked : box14881_15_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram14_run box14881_15_gram14_left_eq box14881_15_gram14_right_eq box14881_15_gram15_checked box14881_15_gram16_checked

def box14881_15_gram12 : Tree 12 := .split 11 0x51939173b081b09795b370939783807353b887b3b983 1 11 (82936448146995) box14881_15_gram13 box14881_15_gram14
private theorem box14881_15_gram12_checked : box14881_15_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram12_run box14881_15_gram12_left_eq box14881_15_gram12_right_eq box14881_15_gram13_checked box14881_15_gram14_checked

def box14881_15_gram8 : Tree 12 := .split 0 0x0 3 11 (-115373566443881) box14881_15_gram9 box14881_15_gram12
private theorem box14881_15_gram8_checked : box14881_15_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram8_run box14881_15_gram8_left_eq box14881_15_gram8_right_eq box14881_15_gram9_checked box14881_15_gram12_checked

def box14881_15_gram6 : Tree 12 := .split 2 0x5183b983 1 11 (65249756082531) box14881_15_gram7 box14881_15_gram8
private theorem box14881_15_gram6_checked : box14881_15_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram6_run box14881_15_gram6_left_eq box14881_15_gram6_right_eq box14881_15_gram7_checked box14881_15_gram8_checked

private def box14881_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram5_right.bind (run row14881Orientation.signs 5 0xb193b983b397978387b3))).map Grid.toRows)
private def box14881_15_gram17_run0 : Option (Grid 12) := box14881_15_gram17_run0Rows.map Grid.ofRows
private theorem box14881_15_gram17_run0_eq : (box14881_15_gram5_right.bind (run row14881Orientation.signs 5 0xb193b983b397978387b3)) = box14881_15_gram17_run0 := by decide +kernel

private theorem box14881_15_gram17_run : box14881_15_gram5_right.bind (run row14881Orientation.signs 5 0xb193b983b397978387b3) = box14881_15_gram17_run0 :=
  box14881_15_gram17_run0_eq

private def box14881_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram17_run0 0 0 3 11 (-79375959093595) false).map Grid.toRows)
private def box14881_15_gram17_left : Option (Grid 12) := box14881_15_gram17_leftRows.map Grid.ofRows
private theorem box14881_15_gram17_left_eq : splitChild? row14881Orientation.signs box14881_15_gram17_run0 0 0 3 11 (-79375959093595) false = box14881_15_gram17_left := by decide +kernel

private def box14881_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram17_run0 0 0 3 11 (-79375959093595) true).map Grid.toRows)
private def box14881_15_gram17_right : Option (Grid 12) := box14881_15_gram17_rightRows.map Grid.ofRows
private theorem box14881_15_gram17_right_eq : splitChild? row14881Orientation.signs box14881_15_gram17_run0 0 0 3 11 (-79375959093595) true = box14881_15_gram17_right := by decide +kernel

private def box14881_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram17_left.bind (run row14881Orientation.signs 3 0xb093b983b073))).map Grid.toRows)
private def box14881_15_gram18_run0 : Option (Grid 12) := box14881_15_gram18_run0Rows.map Grid.ofRows
private theorem box14881_15_gram18_run0_eq : (box14881_15_gram17_left.bind (run row14881Orientation.signs 3 0xb093b983b073)) = box14881_15_gram18_run0 := by decide +kernel

private theorem box14881_15_gram18_run : box14881_15_gram17_left.bind (run row14881Orientation.signs 3 0xb093b983b073) = box14881_15_gram18_run0 :=
  box14881_15_gram18_run0_eq

private def box14881_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram18_run0 0 0 1 11 (87203177921657) false).map Grid.toRows)
private def box14881_15_gram18_left : Option (Grid 12) := box14881_15_gram18_leftRows.map Grid.ofRows
private theorem box14881_15_gram18_left_eq : splitChild? row14881Orientation.signs box14881_15_gram18_run0 0 0 1 11 (87203177921657) false = box14881_15_gram18_left := by decide +kernel

private def box14881_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram18_run0 0 0 1 11 (87203177921657) true).map Grid.toRows)
private def box14881_15_gram18_right : Option (Grid 12) := box14881_15_gram18_rightRows.map Grid.ofRows
private theorem box14881_15_gram18_right_eq : splitChild? row14881Orientation.signs box14881_15_gram18_run0 0 0 1 11 (87203177921657) true = box14881_15_gram18_right := by decide +kernel

private def box14881_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram18_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_15_gram19_run0 : Option (Grid 12) := box14881_15_gram19_run0Rows.map Grid.ofRows
private theorem box14881_15_gram19_run0_eq : (box14881_15_gram18_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_15_gram19_run0 := by decide +kernel

private theorem box14881_15_gram19_run : box14881_15_gram18_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_15_gram19_run0 :=
  box14881_15_gram19_run0_eq

def box14881_15_gram19 : Tree 12 := .close 2 0xb081b031
private theorem box14881_15_gram19_checked : box14881_15_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram19_run (by decide +kernel)

private def box14881_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram18_right.bind (run row14881Orientation.signs 7 0x32102130321021b0b09770b3b081))).map Grid.toRows)
private def box14881_15_gram20_run0 : Option (Grid 12) := box14881_15_gram20_run0Rows.map Grid.ofRows
private theorem box14881_15_gram20_run0_eq : (box14881_15_gram18_right.bind (run row14881Orientation.signs 7 0x32102130321021b0b09770b3b081)) = box14881_15_gram20_run0 := by decide +kernel

private theorem box14881_15_gram20_run : box14881_15_gram18_right.bind (run row14881Orientation.signs 7 0x32102130321021b0b09770b3b081) = box14881_15_gram20_run0 :=
  box14881_15_gram20_run0_eq

private def box14881_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram20_run0 0 0 3 11 (-87942233648182) false).map Grid.toRows)
private def box14881_15_gram20_left : Option (Grid 12) := box14881_15_gram20_leftRows.map Grid.ofRows
private theorem box14881_15_gram20_left_eq : splitChild? row14881Orientation.signs box14881_15_gram20_run0 0 0 3 11 (-87942233648182) false = box14881_15_gram20_left := by decide +kernel

private def box14881_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram20_run0 0 0 3 11 (-87942233648182) true).map Grid.toRows)
private def box14881_15_gram20_right : Option (Grid 12) := box14881_15_gram20_rightRows.map Grid.ofRows
private theorem box14881_15_gram20_right_eq : splitChild? row14881Orientation.signs box14881_15_gram20_run0 0 0 3 11 (-87942233648182) true = box14881_15_gram20_right := by decide +kernel

private def box14881_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram20_left.bind (run row14881Orientation.signs 32 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b25365926052b081408192b032b0612096b75073b2536052603232b094802130321095b375b392b3978380735073b25321b075b853b86397928587b395b3b983b07343b1))).map Grid.toRows)
private def box14881_15_gram21_run0 : Option (Grid 12) := box14881_15_gram21_run0Rows.map Grid.ofRows
private theorem box14881_15_gram21_run0_eq : (box14881_15_gram20_left.bind (run row14881Orientation.signs 32 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b25365926052b081408192b032b0612096b75073b2536052603232b094802130321095b375b392b3978380735073b25321b075b853b86397928587b395b3b983b07343b1)) = box14881_15_gram21_run0 := by decide +kernel

private def box14881_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram21_run0.bind (run row14881Orientation.signs 31 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b2536592))).map Grid.toRows)
private def box14881_15_gram21_run32 : Option (Grid 12) := box14881_15_gram21_run32Rows.map Grid.ofRows
private theorem box14881_15_gram21_run32_eq : (box14881_15_gram21_run0.bind (run row14881Orientation.signs 31 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b2536592)) = box14881_15_gram21_run32 := by decide +kernel

private theorem box14881_15_gram21_run : box14881_15_gram20_left.bind (run row14881Orientation.signs 63 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b25365926052b081408192b032b0612096b75073b2536052603232b094802130321095b375b392b3978380735073b25321b075b853b86397928587b395b3b983b07343b1) = box14881_15_gram21_run32 :=
  run_from_eq row14881Orientation.signs 32 31 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b25365926052b081408192b032b0612096b75073b2536052603232b094802130321095b375b392b3978380735073b25321b075b853b86397928587b395b3b983b07343b1 box14881_15_gram21_run0_eq (box14881_15_gram21_run32_eq)

def box14881_15_gram21 : Tree 12 := .close 63 0x217661b4b67164a996b794a661b4b65365326432618064a996b786b76375b6536532603242b132b021b06375b2537253653294b042b032b06375b25365926052b081408192b032b0612096b75073b2536052603232b094802130321095b375b392b3978380735073b25321b075b853b86397928587b395b3b983b07343b1
private theorem box14881_15_gram21_checked : box14881_15_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram21_run (by decide +kernel)

private def box14881_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram20_right.bind (run row14881Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box14881_15_gram22_run0 : Option (Grid 12) := box14881_15_gram22_run0Rows.map Grid.ofRows
private theorem box14881_15_gram22_run0_eq : (box14881_15_gram20_right.bind (run row14881Orientation.signs 2 0x30b1b031)) = box14881_15_gram22_run0 := by decide +kernel

private theorem box14881_15_gram22_run : box14881_15_gram20_right.bind (run row14881Orientation.signs 2 0x30b1b031) = box14881_15_gram22_run0 :=
  box14881_15_gram22_run0_eq

def box14881_15_gram22 : Tree 12 := .close 2 0x30b1b031
private theorem box14881_15_gram22_checked : box14881_15_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram22_run (by decide +kernel)

def box14881_15_gram20 : Tree 12 := .split 7 0x32102130321021b0b09770b3b081 3 11 (-87942233648182) box14881_15_gram21 box14881_15_gram22
private theorem box14881_15_gram20_checked : box14881_15_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram20_run box14881_15_gram20_left_eq box14881_15_gram20_right_eq box14881_15_gram21_checked box14881_15_gram22_checked

def box14881_15_gram18 : Tree 12 := .split 3 0xb093b983b073 1 11 (87203177921657) box14881_15_gram19 box14881_15_gram20
private theorem box14881_15_gram18_checked : box14881_15_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram18_run box14881_15_gram18_left_eq box14881_15_gram18_right_eq box14881_15_gram19_checked box14881_15_gram20_checked

private def box14881_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram17_right.bind (run row14881Orientation.signs 2 0xb973b931))).map Grid.toRows)
private def box14881_15_gram23_run0 : Option (Grid 12) := box14881_15_gram23_run0Rows.map Grid.ofRows
private theorem box14881_15_gram23_run0_eq : (box14881_15_gram17_right.bind (run row14881Orientation.signs 2 0xb973b931)) = box14881_15_gram23_run0 := by decide +kernel

private theorem box14881_15_gram23_run : box14881_15_gram17_right.bind (run row14881Orientation.signs 2 0xb973b931) = box14881_15_gram23_run0 :=
  box14881_15_gram23_run0_eq

def box14881_15_gram23 : Tree 12 := .close 2 0xb973b931
private theorem box14881_15_gram23_checked : box14881_15_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram23_run (by decide +kernel)

def box14881_15_gram17 : Tree 12 := .split 5 0xb193b983b397978387b3 3 11 (-79375959093595) box14881_15_gram18 box14881_15_gram23
private theorem box14881_15_gram17_checked : box14881_15_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram17_run box14881_15_gram17_left_eq box14881_15_gram17_right_eq box14881_15_gram18_checked box14881_15_gram23_checked

def box14881_15_gram5 : Tree 12 := .split 0 0x0 3 11 (-96508508202769) box14881_15_gram6 box14881_15_gram17
theorem box14881_15_gram5_checked : box14881_15_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram5_run box14881_15_gram5_left_eq box14881_15_gram5_right_eq box14881_15_gram6_checked box14881_15_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
