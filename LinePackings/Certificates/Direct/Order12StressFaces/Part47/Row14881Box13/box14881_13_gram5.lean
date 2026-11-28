module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_13_gram5_run : box14881_13_gram4_left.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram4_left :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram4_left

private def box14881_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram4_left 0 0 3 11 (-94950363753496) false).map Grid.toRows)
private def box14881_13_gram5_left : Option (Grid 12) := box14881_13_gram5_leftRows.map Grid.ofRows
private theorem box14881_13_gram5_left_eq : splitChild? row14881Orientation.signs box14881_13_gram4_left 0 0 3 11 (-94950363753496) false = box14881_13_gram5_left := by decide +kernel

private def box14881_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram4_left 0 0 3 11 (-94950363753496) true).map Grid.toRows)
private def box14881_13_gram5_right : Option (Grid 12) := box14881_13_gram5_rightRows.map Grid.ofRows
private theorem box14881_13_gram5_right_eq : splitChild? row14881Orientation.signs box14881_13_gram4_left 0 0 3 11 (-94950363753496) true = box14881_13_gram5_right := by decide +kernel

private def box14881_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram5_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_13_gram6_run0 : Option (Grid 12) := box14881_13_gram6_run0Rows.map Grid.ofRows
private theorem box14881_13_gram6_run0_eq : (box14881_13_gram5_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_13_gram6_run0 := by decide +kernel

private theorem box14881_13_gram6_run : box14881_13_gram5_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_13_gram6_run0 :=
  box14881_13_gram6_run0_eq

private def box14881_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram6_run0 0 0 1 11 (65351468541363) false).map Grid.toRows)
private def box14881_13_gram6_left : Option (Grid 12) := box14881_13_gram6_leftRows.map Grid.ofRows
private theorem box14881_13_gram6_left_eq : splitChild? row14881Orientation.signs box14881_13_gram6_run0 0 0 1 11 (65351468541363) false = box14881_13_gram6_left := by decide +kernel

private def box14881_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram6_run0 0 0 1 11 (65351468541363) true).map Grid.toRows)
private def box14881_13_gram6_right : Option (Grid 12) := box14881_13_gram6_rightRows.map Grid.ofRows
private theorem box14881_13_gram6_right_eq : splitChild? row14881Orientation.signs box14881_13_gram6_run0 0 0 1 11 (65351468541363) true = box14881_13_gram6_right := by decide +kernel

private def box14881_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram6_left.bind (run row14881Orientation.signs 13 0xb031b180b097b987b387978370838073705350b287b1b081b041))).map Grid.toRows)
private def box14881_13_gram7_run0 : Option (Grid 12) := box14881_13_gram7_run0Rows.map Grid.ofRows
private theorem box14881_13_gram7_run0_eq : (box14881_13_gram6_left.bind (run row14881Orientation.signs 13 0xb031b180b097b987b387978370838073705350b287b1b081b041)) = box14881_13_gram7_run0 := by decide +kernel

private theorem box14881_13_gram7_run : box14881_13_gram6_left.bind (run row14881Orientation.signs 13 0xb031b180b097b987b387978370838073705350b287b1b081b041) = box14881_13_gram7_run0 :=
  box14881_13_gram7_run0_eq

def box14881_13_gram7 : Tree 12 := .close 13 0xb031b180b097b987b387978370838073705350b287b1b081b041
private theorem box14881_13_gram7_checked : box14881_13_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram7_run (by decide +kernel)

private theorem box14881_13_gram8_run : box14881_13_gram6_right.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram6_right :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram6_right

private def box14881_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram6_right 0 0 3 11 (-113951967433842) false).map Grid.toRows)
private def box14881_13_gram8_left : Option (Grid 12) := box14881_13_gram8_leftRows.map Grid.ofRows
private theorem box14881_13_gram8_left_eq : splitChild? row14881Orientation.signs box14881_13_gram6_right 0 0 3 11 (-113951967433842) false = box14881_13_gram8_left := by decide +kernel

private def box14881_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram6_right 0 0 3 11 (-113951967433842) true).map Grid.toRows)
private def box14881_13_gram8_right : Option (Grid 12) := box14881_13_gram8_rightRows.map Grid.ofRows
private theorem box14881_13_gram8_right_eq : splitChild? row14881Orientation.signs box14881_13_gram6_right 0 0 3 11 (-113951967433842) true = box14881_13_gram8_right := by decide +kernel

private def box14881_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram8_left.bind (run row14881Orientation.signs 32 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b2856592408184b092b082b042b082b592b3b253408121b0b25092303210b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983))).map Grid.toRows)
private def box14881_13_gram9_run0 : Option (Grid 12) := box14881_13_gram9_run0Rows.map Grid.ofRows
private theorem box14881_13_gram9_run0_eq : (box14881_13_gram8_left.bind (run row14881Orientation.signs 32 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b2856592408184b092b082b042b082b592b3b253408121b0b25092303210b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983)) = box14881_13_gram9_run0 := by decide +kernel

private def box14881_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram9_run0.bind (run row14881Orientation.signs 32 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b28565924081))).map Grid.toRows)
private def box14881_13_gram9_run32 : Option (Grid 12) := box14881_13_gram9_run32Rows.map Grid.ofRows
private theorem box14881_13_gram9_run32_eq : (box14881_13_gram9_run0.bind (run row14881Orientation.signs 32 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b28565924081)) = box14881_13_gram9_run32 := by decide +kernel

private def box14881_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram9_run32.bind (run row14881Orientation.signs 12 0x6432432132b04230213064a932b896b794a682b5b2859675))).map Grid.toRows)
private def box14881_13_gram9_run64 : Option (Grid 12) := box14881_13_gram9_run64Rows.map Grid.ofRows
private theorem box14881_13_gram9_run64_eq : (box14881_13_gram9_run32.bind (run row14881Orientation.signs 12 0x6432432132b04230213064a932b896b794a682b5b2859675)) = box14881_13_gram9_run64 := by decide +kernel

private theorem box14881_13_gram9_run : box14881_13_gram8_left.bind (run row14881Orientation.signs 76 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b2856592408184b092b082b042b082b592b3b253408121b0b25092303210b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983) = box14881_13_gram9_run64 :=
  run_from_eq row14881Orientation.signs 32 44 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b2856592408184b092b082b042b082b592b3b253408121b0b25092303210b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983 box14881_13_gram9_run0_eq (run_from_eq row14881Orientation.signs 32 12 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b28565924081 box14881_13_gram9_run32_eq (box14881_13_gram9_run64_eq))

def box14881_13_gram9 : Tree 12 := .close 76 0x6432432132b04230213064a932b896b794a682b5b2859675637596a442b3b65365326432b0324081432194b084b082b032b04230213032b882b5b28563756532408184b043b082b032b09480428032b882b5b2856592408184b092b082b042b082b592b3b253408121b0b25092303210b05221b0215051b86397b09795b370939783817351738073507350b275b853b896b787b3b093b983
private theorem box14881_13_gram9_checked : box14881_13_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram9_run (by decide +kernel)

private def box14881_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram8_right.bind (run row14881Orientation.signs 12 0xb081408181939173b09770939783807353b8928587b3b983))).map Grid.toRows)
private def box14881_13_gram10_run0 : Option (Grid 12) := box14881_13_gram10_run0Rows.map Grid.ofRows
private theorem box14881_13_gram10_run0_eq : (box14881_13_gram8_right.bind (run row14881Orientation.signs 12 0xb081408181939173b09770939783807353b8928587b3b983)) = box14881_13_gram10_run0 := by decide +kernel

private theorem box14881_13_gram10_run : box14881_13_gram8_right.bind (run row14881Orientation.signs 12 0xb081408181939173b09770939783807353b8928587b3b983) = box14881_13_gram10_run0 :=
  box14881_13_gram10_run0_eq

private def box14881_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram10_run0 0 0 1 11 (83159485465837) false).map Grid.toRows)
private def box14881_13_gram10_left : Option (Grid 12) := box14881_13_gram10_leftRows.map Grid.ofRows
private theorem box14881_13_gram10_left_eq : splitChild? row14881Orientation.signs box14881_13_gram10_run0 0 0 1 11 (83159485465837) false = box14881_13_gram10_left := by decide +kernel

private def box14881_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram10_run0 0 0 1 11 (83159485465837) true).map Grid.toRows)
private def box14881_13_gram10_right : Option (Grid 12) := box14881_13_gram10_rightRows.map Grid.ofRows
private theorem box14881_13_gram10_right_eq : splitChild? row14881Orientation.signs box14881_13_gram10_run0 0 0 1 11 (83159485465837) true = box14881_13_gram10_right := by decide +kernel

private def box14881_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram10_left.bind (run row14881Orientation.signs 3 0x30b1b031b081))).map Grid.toRows)
private def box14881_13_gram11_run0 : Option (Grid 12) := box14881_13_gram11_run0Rows.map Grid.ofRows
private theorem box14881_13_gram11_run0_eq : (box14881_13_gram10_left.bind (run row14881Orientation.signs 3 0x30b1b031b081)) = box14881_13_gram11_run0 := by decide +kernel

private theorem box14881_13_gram11_run : box14881_13_gram10_left.bind (run row14881Orientation.signs 3 0x30b1b031b081) = box14881_13_gram11_run0 :=
  box14881_13_gram11_run0_eq

def box14881_13_gram11 : Tree 12 := .close 3 0x30b1b031b081
private theorem box14881_13_gram11_checked : box14881_13_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram11_run (by decide +kernel)

private def box14881_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram10_right.bind (run row14881Orientation.signs 8 0x321021303210213032102130321021b0))).map Grid.toRows)
private def box14881_13_gram12_run0 : Option (Grid 12) := box14881_13_gram12_run0Rows.map Grid.ofRows
private theorem box14881_13_gram12_run0_eq : (box14881_13_gram10_right.bind (run row14881Orientation.signs 8 0x321021303210213032102130321021b0)) = box14881_13_gram12_run0 := by decide +kernel

private theorem box14881_13_gram12_run : box14881_13_gram10_right.bind (run row14881Orientation.signs 8 0x321021303210213032102130321021b0) = box14881_13_gram12_run0 :=
  box14881_13_gram12_run0_eq

private def box14881_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram12_run0 0 0 3 11 (-104451165593669) false).map Grid.toRows)
private def box14881_13_gram12_left : Option (Grid 12) := box14881_13_gram12_leftRows.map Grid.ofRows
private theorem box14881_13_gram12_left_eq : splitChild? row14881Orientation.signs box14881_13_gram12_run0 0 0 3 11 (-104451165593669) false = box14881_13_gram12_left := by decide +kernel

private def box14881_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram12_run0 0 0 3 11 (-104451165593669) true).map Grid.toRows)
private def box14881_13_gram12_right : Option (Grid 12) := box14881_13_gram12_rightRows.map Grid.ofRows
private theorem box14881_13_gram12_right_eq : splitChild? row14881Orientation.signs box14881_13_gram12_run0 0 0 3 11 (-104451165593669) true = box14881_13_gram12_right := by decide +kernel

private def box14881_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram12_left.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5b6959675637590b3b2536592b052408194b084b092b032b0948096b76397b29595b375b392b39783b08380735073b25375b853b8928587b395b3b983b07343b1))).map Grid.toRows)
private def box14881_13_gram13_run0 : Option (Grid 12) := box14881_13_gram13_run0Rows.map Grid.ofRows
private theorem box14881_13_gram13_run0_eq : (box14881_13_gram12_left.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5b6959675637590b3b2536592b052408194b084b092b032b0948096b76397b29595b375b392b39783b08380735073b25375b853b8928587b395b3b983b07343b1)) = box14881_13_gram13_run0 := by decide +kernel

private def box14881_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram13_run0.bind (run row14881Orientation.signs 20 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5))).map Grid.toRows)
private def box14881_13_gram13_run32 : Option (Grid 12) := box14881_13_gram13_run32Rows.map Grid.ofRows
private theorem box14881_13_gram13_run32_eq : (box14881_13_gram13_run0.bind (run row14881Orientation.signs 20 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5)) = box14881_13_gram13_run32 := by decide +kernel

private theorem box14881_13_gram13_run : box14881_13_gram12_left.bind (run row14881Orientation.signs 52 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5b6959675637590b3b2536592b052408194b084b092b032b0948096b76397b29595b375b392b39783b08380735073b25375b853b8928587b395b3b983b07343b1) = box14881_13_gram13_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5b6959675637590b3b2536592b052408194b084b092b032b0948096b76397b29595b375b392b39783b08380735073b25375b853b8928587b395b3b983b07343b1 box14881_13_gram13_run0_eq (box14881_13_gram13_run32_eq)

def box14881_13_gram13 : Tree 12 := .close 52 0x42a994a6a296967596a492b36532643242b194b092b042b032b021b09480213064a932b896b782b5b6959675637590b3b2536592b052408194b084b092b032b0948096b76397b29595b375b392b39783b08380735073b25375b853b8928587b395b3b983b07343b1
private theorem box14881_13_gram13_checked : box14881_13_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram13_run (by decide +kernel)

private def box14881_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram12_right.bind (run row14881Orientation.signs 32 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b896b782b5b67596756375b25343b26592b05242b192b032b09480213095b375b3978380735073b25394b042b032b075b853b896b797b387b392b3b983b073b253))).map Grid.toRows)
private def box14881_13_gram14_run0 : Option (Grid 12) := box14881_13_gram14_run0Rows.map Grid.ofRows
private theorem box14881_13_gram14_run0_eq : (box14881_13_gram12_right.bind (run row14881Orientation.signs 32 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b896b782b5b67596756375b25343b26592b05242b192b032b09480213095b375b3978380735073b25394b042b032b075b853b896b797b387b392b3b983b073b253)) = box14881_13_gram14_run0 := by decide +kernel

private def box14881_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram14_run0.bind (run row14881Orientation.signs 29 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b8))).map Grid.toRows)
private def box14881_13_gram14_run32 : Option (Grid 12) := box14881_13_gram14_run32Rows.map Grid.ofRows
private theorem box14881_13_gram14_run32_eq : (box14881_13_gram14_run0.bind (run row14881Orientation.signs 29 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b8)) = box14881_13_gram14_run32 := by decide +kernel

private theorem box14881_13_gram14_run : box14881_13_gram12_right.bind (run row14881Orientation.signs 61 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b896b782b5b67596756375b25343b26592b05242b192b032b09480213095b375b3978380735073b25394b042b032b075b853b896b797b387b392b3b983b073b253) = box14881_13_gram14_run32 :=
  run_from_eq row14881Orientation.signs 32 29 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b896b782b5b67596756375b25343b26592b05242b192b032b09480213095b375b3978380735073b25394b042b032b075b853b896b797b387b392b3b983b073b253 box14881_13_gram14_run0_eq (box14881_13_gram14_run32_eq)

def box14881_13_gram14 : Tree 12 := .close 61 0x643242b132b021b0213064a942a932b896b794a6a29682b59675637592b3b653b25343b26532643242b1b08194b092b042b032b0213064a932b896b782b5b67596756375b25343b26592b05242b192b032b09480213095b375b3978380735073b25394b042b032b075b853b896b797b387b392b3b983b073b253
private theorem box14881_13_gram14_checked : box14881_13_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram14_run (by decide +kernel)

def box14881_13_gram12 : Tree 12 := .split 8 0x321021303210213032102130321021b0 3 11 (-104451165593669) box14881_13_gram13 box14881_13_gram14
private theorem box14881_13_gram12_checked : box14881_13_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram12_run box14881_13_gram12_left_eq box14881_13_gram12_right_eq box14881_13_gram13_checked box14881_13_gram14_checked

def box14881_13_gram10 : Tree 12 := .split 12 0xb081408181939173b09770939783807353b8928587b3b983 1 11 (83159485465837) box14881_13_gram11 box14881_13_gram12
private theorem box14881_13_gram10_checked : box14881_13_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram10_run box14881_13_gram10_left_eq box14881_13_gram10_right_eq box14881_13_gram11_checked box14881_13_gram12_checked

def box14881_13_gram8 : Tree 12 := .split 0 0x0 3 11 (-113951967433842) box14881_13_gram9 box14881_13_gram10
private theorem box14881_13_gram8_checked : box14881_13_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram8_run box14881_13_gram8_left_eq box14881_13_gram8_right_eq box14881_13_gram9_checked box14881_13_gram10_checked

def box14881_13_gram6 : Tree 12 := .split 1 0x53b8 1 11 (65351468541363) box14881_13_gram7 box14881_13_gram8
private theorem box14881_13_gram6_checked : box14881_13_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram6_run box14881_13_gram6_left_eq box14881_13_gram6_right_eq box14881_13_gram7_checked box14881_13_gram8_checked

private def box14881_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram5_right.bind (run row14881Orientation.signs 6 0xb193b983b397b097978387b3))).map Grid.toRows)
private def box14881_13_gram15_run0 : Option (Grid 12) := box14881_13_gram15_run0Rows.map Grid.ofRows
private theorem box14881_13_gram15_run0_eq : (box14881_13_gram5_right.bind (run row14881Orientation.signs 6 0xb193b983b397b097978387b3)) = box14881_13_gram15_run0 := by decide +kernel

private theorem box14881_13_gram15_run : box14881_13_gram5_right.bind (run row14881Orientation.signs 6 0xb193b983b397b097978387b3) = box14881_13_gram15_run0 :=
  box14881_13_gram15_run0_eq

private def box14881_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram15_run0 0 0 3 11 (-77611228554257) false).map Grid.toRows)
private def box14881_13_gram15_left : Option (Grid 12) := box14881_13_gram15_leftRows.map Grid.ofRows
private theorem box14881_13_gram15_left_eq : splitChild? row14881Orientation.signs box14881_13_gram15_run0 0 0 3 11 (-77611228554257) false = box14881_13_gram15_left := by decide +kernel

private def box14881_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram15_run0 0 0 3 11 (-77611228554257) true).map Grid.toRows)
private def box14881_13_gram15_right : Option (Grid 12) := box14881_13_gram15_rightRows.map Grid.ofRows
private theorem box14881_13_gram15_right_eq : splitChild? row14881Orientation.signs box14881_13_gram15_run0 0 0 3 11 (-77611228554257) true = box14881_13_gram15_right := by decide +kernel

private def box14881_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram15_left.bind (run row14881Orientation.signs 8 0x96b795b3978353b8928587b3b093b983))).map Grid.toRows)
private def box14881_13_gram16_run0 : Option (Grid 12) := box14881_13_gram16_run0Rows.map Grid.ofRows
private theorem box14881_13_gram16_run0_eq : (box14881_13_gram15_left.bind (run row14881Orientation.signs 8 0x96b795b3978353b8928587b3b093b983)) = box14881_13_gram16_run0 := by decide +kernel

private theorem box14881_13_gram16_run : box14881_13_gram15_left.bind (run row14881Orientation.signs 8 0x96b795b3978353b8928587b3b093b983) = box14881_13_gram16_run0 :=
  box14881_13_gram16_run0_eq

private def box14881_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram16_run0 0 0 1 11 (88572073985196) false).map Grid.toRows)
private def box14881_13_gram16_left : Option (Grid 12) := box14881_13_gram16_leftRows.map Grid.ofRows
private theorem box14881_13_gram16_left_eq : splitChild? row14881Orientation.signs box14881_13_gram16_run0 0 0 1 11 (88572073985196) false = box14881_13_gram16_left := by decide +kernel

private def box14881_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram16_run0 0 0 1 11 (88572073985196) true).map Grid.toRows)
private def box14881_13_gram16_right : Option (Grid 12) := box14881_13_gram16_rightRows.map Grid.ofRows
private theorem box14881_13_gram16_right_eq : splitChild? row14881Orientation.signs box14881_13_gram16_run0 0 0 1 11 (88572073985196) true = box14881_13_gram16_right := by decide +kernel

private def box14881_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram16_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_13_gram17_run0 : Option (Grid 12) := box14881_13_gram17_run0Rows.map Grid.ofRows
private theorem box14881_13_gram17_run0_eq : (box14881_13_gram16_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_13_gram17_run0 := by decide +kernel

private theorem box14881_13_gram17_run : box14881_13_gram16_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_13_gram17_run0 :=
  box14881_13_gram17_run0_eq

def box14881_13_gram17 : Tree 12 := .close 2 0xb081b031
private theorem box14881_13_gram17_checked : box14881_13_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram17_run (by decide +kernel)

private def box14881_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram16_right.bind (run row14881Orientation.signs 23 0x63b7b69292b0b25332b0b253615232b021b0b253659292b032b092b3b25332b0b253321021b051b8b09770b3b081))).map Grid.toRows)
private def box14881_13_gram18_run0 : Option (Grid 12) := box14881_13_gram18_run0Rows.map Grid.ofRows
private theorem box14881_13_gram18_run0_eq : (box14881_13_gram16_right.bind (run row14881Orientation.signs 23 0x63b7b69292b0b25332b0b253615232b021b0b253659292b032b092b3b25332b0b253321021b051b8b09770b3b081)) = box14881_13_gram18_run0 := by decide +kernel

private theorem box14881_13_gram18_run : box14881_13_gram16_right.bind (run row14881Orientation.signs 23 0x63b7b69292b0b25332b0b253615232b021b0b253659292b032b092b3b25332b0b253321021b051b8b09770b3b081) = box14881_13_gram18_run0 :=
  box14881_13_gram18_run0_eq

private def box14881_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram18_run0 0 0 3 11 (-86280796153877) false).map Grid.toRows)
private def box14881_13_gram18_left : Option (Grid 12) := box14881_13_gram18_leftRows.map Grid.ofRows
private theorem box14881_13_gram18_left_eq : splitChild? row14881Orientation.signs box14881_13_gram18_run0 0 0 3 11 (-86280796153877) false = box14881_13_gram18_left := by decide +kernel

private def box14881_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram18_run0 0 0 3 11 (-86280796153877) true).map Grid.toRows)
private def box14881_13_gram18_right : Option (Grid 12) := box14881_13_gram18_rightRows.map Grid.ofRows
private theorem box14881_13_gram18_right_eq : splitChild? row14881Orientation.signs box14881_13_gram18_run0 0 0 3 11 (-86280796153877) true = box14881_13_gram18_right := by decide +kernel

private def box14881_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram18_left.bind (run row14881Orientation.signs 32 0x4362634242b1436164a996b761b794a69675637561b4b653b25365326432613242b194b032b021b064a996b7b67596756375617595b375b39783b25343b2653242b140b194b042b032b021b053b8637587b375b3b983b073b2536532))).map Grid.toRows)
private def box14881_13_gram19_run0 : Option (Grid 12) := box14881_13_gram19_run0Rows.map Grid.ofRows
private theorem box14881_13_gram19_run0_eq : (box14881_13_gram18_left.bind (run row14881Orientation.signs 32 0x4362634242b1436164a996b761b794a69675637561b4b653b25365326432613242b194b032b021b064a996b7b67596756375617595b375b39783b25343b2653242b140b194b042b032b021b053b8637587b375b3b983b073b2536532)) = box14881_13_gram19_run0 := by decide +kernel

private def box14881_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram19_run0.bind (run row14881Orientation.signs 14 0x4362634242b1436164a996b761b794a69675637561b4b653b2536532))).map Grid.toRows)
private def box14881_13_gram19_run32 : Option (Grid 12) := box14881_13_gram19_run32Rows.map Grid.ofRows
private theorem box14881_13_gram19_run32_eq : (box14881_13_gram19_run0.bind (run row14881Orientation.signs 14 0x4362634242b1436164a996b761b794a69675637561b4b653b2536532)) = box14881_13_gram19_run32 := by decide +kernel

private theorem box14881_13_gram19_run : box14881_13_gram18_left.bind (run row14881Orientation.signs 46 0x4362634242b1436164a996b761b794a69675637561b4b653b25365326432613242b194b032b021b064a996b7b67596756375617595b375b39783b25343b2653242b140b194b042b032b021b053b8637587b375b3b983b073b2536532) = box14881_13_gram19_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x4362634242b1436164a996b761b794a69675637561b4b653b25365326432613242b194b032b021b064a996b7b67596756375617595b375b39783b25343b2653242b140b194b042b032b021b053b8637587b375b3b983b073b2536532 box14881_13_gram19_run0_eq (box14881_13_gram19_run32_eq)

def box14881_13_gram19 : Tree 12 := .close 46 0x4362634242b1436164a996b761b794a69675637561b4b653b25365326432613242b194b032b021b064a996b7b67596756375617595b375b39783b25343b2653242b140b194b042b032b021b053b8637587b375b3b983b073b2536532
private theorem box14881_13_gram19_checked : box14881_13_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram19_run (by decide +kernel)

private def box14881_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram18_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram20_run0 : Option (Grid 12) := box14881_13_gram20_run0Rows.map Grid.ofRows
private theorem box14881_13_gram20_run0_eq : (box14881_13_gram18_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram20_run0 := by decide +kernel

private theorem box14881_13_gram20_run : box14881_13_gram18_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram20_run0 :=
  box14881_13_gram20_run0_eq

def box14881_13_gram20 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram20_checked : box14881_13_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram20_run (by decide +kernel)

def box14881_13_gram18 : Tree 12 := .split 23 0x63b7b69292b0b25332b0b253615232b021b0b253659292b032b092b3b25332b0b253321021b051b8b09770b3b081 3 11 (-86280796153877) box14881_13_gram19 box14881_13_gram20
private theorem box14881_13_gram18_checked : box14881_13_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram18_run box14881_13_gram18_left_eq box14881_13_gram18_right_eq box14881_13_gram19_checked box14881_13_gram20_checked

def box14881_13_gram16 : Tree 12 := .split 8 0x96b795b3978353b8928587b3b093b983 1 11 (88572073985196) box14881_13_gram17 box14881_13_gram18
private theorem box14881_13_gram16_checked : box14881_13_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram16_run box14881_13_gram16_left_eq box14881_13_gram16_right_eq box14881_13_gram17_checked box14881_13_gram18_checked

private def box14881_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram15_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031))).map Grid.toRows)
private def box14881_13_gram21_run0 : Option (Grid 12) := box14881_13_gram21_run0Rows.map Grid.ofRows
private theorem box14881_13_gram21_run0_eq : (box14881_13_gram15_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031)) = box14881_13_gram21_run0 := by decide +kernel

private theorem box14881_13_gram21_run : box14881_13_gram15_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031) = box14881_13_gram21_run0 :=
  box14881_13_gram21_run0_eq

def box14881_13_gram21 : Tree 12 := .close 4 0x807380b170b1b031
private theorem box14881_13_gram21_checked : box14881_13_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram21_run (by decide +kernel)

def box14881_13_gram15 : Tree 12 := .split 6 0xb193b983b397b097978387b3 3 11 (-77611228554257) box14881_13_gram16 box14881_13_gram21
private theorem box14881_13_gram15_checked : box14881_13_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram15_run box14881_13_gram15_left_eq box14881_13_gram15_right_eq box14881_13_gram16_checked box14881_13_gram21_checked

def box14881_13_gram5 : Tree 12 := .split 0 0x0 3 11 (-94950363753496) box14881_13_gram6 box14881_13_gram15
theorem box14881_13_gram5_checked : box14881_13_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram5_run box14881_13_gram5_left_eq box14881_13_gram5_right_eq box14881_13_gram6_checked box14881_13_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
