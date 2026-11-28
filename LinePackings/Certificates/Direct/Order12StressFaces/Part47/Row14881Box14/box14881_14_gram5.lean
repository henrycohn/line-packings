module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_14_gram5_run : box14881_14_gram4_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram4_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram4_left

private def box14881_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram4_left 0 0 3 11 (-95728907156056) false).map Grid.toRows)
private def box14881_14_gram5_left : Option (Grid 12) := box14881_14_gram5_leftRows.map Grid.ofRows
private theorem box14881_14_gram5_left_eq : splitChild? row14881Orientation.signs box14881_14_gram4_left 0 0 3 11 (-95728907156056) false = box14881_14_gram5_left := by decide +kernel

private def box14881_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram4_left 0 0 3 11 (-95728907156056) true).map Grid.toRows)
private def box14881_14_gram5_right : Option (Grid 12) := box14881_14_gram5_rightRows.map Grid.ofRows
private theorem box14881_14_gram5_right_eq : splitChild? row14881Orientation.signs box14881_14_gram4_left 0 0 3 11 (-95728907156056) true = box14881_14_gram5_right := by decide +kernel

private theorem box14881_14_gram6_run : box14881_14_gram5_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram5_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram5_left

private def box14881_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram5_left 0 0 1 11 (64787487698719) false).map Grid.toRows)
private def box14881_14_gram6_left : Option (Grid 12) := box14881_14_gram6_leftRows.map Grid.ofRows
private theorem box14881_14_gram6_left_eq : splitChild? row14881Orientation.signs box14881_14_gram5_left 0 0 1 11 (64787487698719) false = box14881_14_gram6_left := by decide +kernel

private def box14881_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram5_left 0 0 1 11 (64787487698719) true).map Grid.toRows)
private def box14881_14_gram6_right : Option (Grid 12) := box14881_14_gram6_rightRows.map Grid.ofRows
private theorem box14881_14_gram6_right_eq : splitChild? row14881Orientation.signs box14881_14_gram5_left 0 0 1 11 (64787487698719) true = box14881_14_gram6_right := by decide +kernel

private def box14881_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram6_left.bind (run row14881Orientation.signs 21 0xb08580735073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081b041))).map Grid.toRows)
private def box14881_14_gram7_run0 : Option (Grid 12) := box14881_14_gram7_run0Rows.map Grid.ofRows
private theorem box14881_14_gram7_run0_eq : (box14881_14_gram6_left.bind (run row14881Orientation.signs 21 0xb08580735073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081b041)) = box14881_14_gram7_run0 := by decide +kernel

private theorem box14881_14_gram7_run : box14881_14_gram6_left.bind (run row14881Orientation.signs 21 0xb08580735073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081b041) = box14881_14_gram7_run0 :=
  box14881_14_gram7_run0_eq

def box14881_14_gram7 : Tree 12 := .close 21 0xb08580735073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081b041
private theorem box14881_14_gram7_checked : box14881_14_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram7_run (by decide +kernel)

private theorem box14881_14_gram8_run : box14881_14_gram6_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram6_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram6_right

private def box14881_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram6_right 0 0 3 11 (-114662326253798) false).map Grid.toRows)
private def box14881_14_gram8_left : Option (Grid 12) := box14881_14_gram8_leftRows.map Grid.ofRows
private theorem box14881_14_gram8_left_eq : splitChild? row14881Orientation.signs box14881_14_gram6_right 0 0 3 11 (-114662326253798) false = box14881_14_gram8_left := by decide +kernel

private def box14881_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram6_right 0 0 3 11 (-114662326253798) true).map Grid.toRows)
private def box14881_14_gram8_right : Option (Grid 12) := box14881_14_gram8_rightRows.map Grid.ofRows
private theorem box14881_14_gram8_right_eq : splitChild? row14881Orientation.signs box14881_14_gram6_right 0 0 3 11 (-114662326253798) true = box14881_14_gram8_right := by decide +kernel

private def box14881_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram8_left.bind (run row14881Orientation.signs 20 0x2150321050b2519391738173b052639795b397838073507321b075b853b896b787b3b093b983b073))).map Grid.toRows)
private def box14881_14_gram9_run0 : Option (Grid 12) := box14881_14_gram9_run0Rows.map Grid.ofRows
private theorem box14881_14_gram9_run0_eq : (box14881_14_gram8_left.bind (run row14881Orientation.signs 20 0x2150321050b2519391738173b052639795b397838073507321b075b853b896b787b3b093b983b073)) = box14881_14_gram9_run0 := by decide +kernel

private theorem box14881_14_gram9_run : box14881_14_gram8_left.bind (run row14881Orientation.signs 20 0x2150321050b2519391738173b052639795b397838073507321b075b853b896b787b3b093b983b073) = box14881_14_gram9_run0 :=
  box14881_14_gram9_run0_eq

private def box14881_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram9_run0 0 0 1 11 (82792050418724) false).map Grid.toRows)
private def box14881_14_gram9_left : Option (Grid 12) := box14881_14_gram9_leftRows.map Grid.ofRows
private theorem box14881_14_gram9_left_eq : splitChild? row14881Orientation.signs box14881_14_gram9_run0 0 0 1 11 (82792050418724) false = box14881_14_gram9_left := by decide +kernel

private def box14881_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram9_run0 0 0 1 11 (82792050418724) true).map Grid.toRows)
private def box14881_14_gram9_right : Option (Grid 12) := box14881_14_gram9_rightRows.map Grid.ofRows
private theorem box14881_14_gram9_right_eq : splitChild? row14881Orientation.signs box14881_14_gram9_run0 0 0 1 11 (82792050418724) true = box14881_14_gram9_right := by decide +kernel

private def box14881_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram9_left.bind (run row14881Orientation.signs 15 0x321032b821b882b5b28582b1213032b882b5b25332b0b25050b850b2b081))).map Grid.toRows)
private def box14881_14_gram10_run0 : Option (Grid 12) := box14881_14_gram10_run0Rows.map Grid.ofRows
private theorem box14881_14_gram10_run0_eq : (box14881_14_gram9_left.bind (run row14881Orientation.signs 15 0x321032b821b882b5b28582b1213032b882b5b25332b0b25050b850b2b081)) = box14881_14_gram10_run0 := by decide +kernel

private theorem box14881_14_gram10_run : box14881_14_gram9_left.bind (run row14881Orientation.signs 15 0x321032b821b882b5b28582b1213032b882b5b25332b0b25050b850b2b081) = box14881_14_gram10_run0 :=
  box14881_14_gram10_run0_eq

def box14881_14_gram10 : Tree 12 := .close 15 0x321032b821b882b5b28582b1213032b882b5b25332b0b25050b850b2b081
private theorem box14881_14_gram10_checked : box14881_14_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram10_run (by decide +kernel)

private def box14881_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram9_right.bind (run row14881Orientation.signs 32 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b832b882b5b285637587b342b390b3b093b98343b2b082653242b14081b32182b032b0213032b882b5b285659292b082b042b032b082b592b3b2539230321021b0))).map Grid.toRows)
private def box14881_14_gram11_run0 : Option (Grid 12) := box14881_14_gram11_run0Rows.map Grid.ofRows
private theorem box14881_14_gram11_run0_eq : (box14881_14_gram9_right.bind (run row14881Orientation.signs 32 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b832b882b5b285637587b342b390b3b093b98343b2b082653242b14081b32182b032b0213032b882b5b285659292b082b042b032b082b592b3b2539230321021b0)) = box14881_14_gram11_run0 := by decide +kernel

private def box14881_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram11_run0.bind (run row14881Orientation.signs 32 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b8))).map Grid.toRows)
private def box14881_14_gram11_run32 : Option (Grid 12) := box14881_14_gram11_run32Rows.map Grid.ofRows
private theorem box14881_14_gram11_run32_eq : (box14881_14_gram11_run0.bind (run row14881Orientation.signs 32 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b8)) = box14881_14_gram11_run32 := by decide +kernel

private def box14881_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram11_run32.bind (run row14881Orientation.signs 2 0x842184b0))).map Grid.toRows)
private def box14881_14_gram11_run64 : Option (Grid 12) := box14881_14_gram11_run64Rows.map Grid.ofRows
private theorem box14881_14_gram11_run64_eq : (box14881_14_gram11_run32.bind (run row14881Orientation.signs 2 0x842184b0)) = box14881_14_gram11_run64 := by decide +kernel

private theorem box14881_14_gram11_run : box14881_14_gram9_right.bind (run row14881Orientation.signs 66 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b832b882b5b285637587b342b390b3b093b98343b2b082653242b14081b32182b032b0213032b882b5b285659292b082b042b032b082b592b3b2539230321021b0) = box14881_14_gram11_run64 :=
  run_from_eq row14881Orientation.signs 32 34 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b832b882b5b285637587b342b390b3b093b98343b2b082653242b14081b32182b032b0213032b882b5b285659292b082b042b032b082b592b3b2539230321021b0 box14881_14_gram11_run0_eq (run_from_eq row14881Orientation.signs 32 2 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b8 box14881_14_gram11_run32_eq (box14881_14_gram11_run64_eq))

def box14881_14_gram11 : Tree 12 := .close 66 0x842184b021b02130321042a932b894a6a29682b5b285967596a495b375b392b3b9839783b083b0826532643282b142b14081b32194b084b092b021b094802130321053b832b882b5b285637587b342b390b3b093b98343b2b082653242b14081b32182b032b0213032b882b5b285659292b082b042b032b082b592b3b2539230321021b0
private theorem box14881_14_gram11_checked : box14881_14_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram11_run (by decide +kernel)

def box14881_14_gram9 : Tree 12 := .split 20 0x2150321050b2519391738173b052639795b397838073507321b075b853b896b787b3b093b983b073 1 11 (82792050418724) box14881_14_gram10 box14881_14_gram11
private theorem box14881_14_gram9_checked : box14881_14_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram9_run box14881_14_gram9_left_eq box14881_14_gram9_right_eq box14881_14_gram10_checked box14881_14_gram11_checked

private def box14881_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram8_right.bind (run row14881Orientation.signs 10 0xb08181939173b09770939783807353b887b3b983))).map Grid.toRows)
private def box14881_14_gram12_run0 : Option (Grid 12) := box14881_14_gram12_run0Rows.map Grid.ofRows
private theorem box14881_14_gram12_run0_eq : (box14881_14_gram8_right.bind (run row14881Orientation.signs 10 0xb08181939173b09770939783807353b887b3b983)) = box14881_14_gram12_run0 := by decide +kernel

private theorem box14881_14_gram12_run : box14881_14_gram8_right.bind (run row14881Orientation.signs 10 0xb08181939173b09770939783807353b887b3b983) = box14881_14_gram12_run0 :=
  box14881_14_gram12_run0_eq

private def box14881_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram12_run0 0 0 1 11 (82792050418724) false).map Grid.toRows)
private def box14881_14_gram12_left : Option (Grid 12) := box14881_14_gram12_leftRows.map Grid.ofRows
private theorem box14881_14_gram12_left_eq : splitChild? row14881Orientation.signs box14881_14_gram12_run0 0 0 1 11 (82792050418724) false = box14881_14_gram12_left := by decide +kernel

private def box14881_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram12_run0 0 0 1 11 (82792050418724) true).map Grid.toRows)
private def box14881_14_gram12_right : Option (Grid 12) := box14881_14_gram12_rightRows.map Grid.ofRows
private theorem box14881_14_gram12_right_eq : splitChild? row14881Orientation.signs box14881_14_gram12_run0 0 0 1 11 (82792050418724) true = box14881_14_gram12_right := by decide +kernel

private def box14881_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram12_left.bind (run row14881Orientation.signs 27 0xb231321032b821b882b5b28582b1b281218082b5b25332b0b2503210b09781939173507350b2b08121b070b975b89783807387b1b081))).map Grid.toRows)
private def box14881_14_gram13_run0 : Option (Grid 12) := box14881_14_gram13_run0Rows.map Grid.ofRows
private theorem box14881_14_gram13_run0_eq : (box14881_14_gram12_left.bind (run row14881Orientation.signs 27 0xb231321032b821b882b5b28582b1b281218082b5b25332b0b2503210b09781939173507350b2b08121b070b975b89783807387b1b081)) = box14881_14_gram13_run0 := by decide +kernel

private theorem box14881_14_gram13_run : box14881_14_gram12_left.bind (run row14881Orientation.signs 27 0xb231321032b821b882b5b28582b1b281218082b5b25332b0b2503210b09781939173507350b2b08121b070b975b89783807387b1b081) = box14881_14_gram13_run0 :=
  box14881_14_gram13_run0_eq

def box14881_14_gram13 : Tree 12 := .close 27 0xb231321032b821b882b5b28582b1b281218082b5b25332b0b2503210b09781939173507350b2b08121b070b975b89783807387b1b081
private theorem box14881_14_gram13_checked : box14881_14_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram13_run (by decide +kernel)

private def box14881_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram12_right.bind (run row14881Orientation.signs 8 0x321021303210213032102130321021b0))).map Grid.toRows)
private def box14881_14_gram14_run0 : Option (Grid 12) := box14881_14_gram14_run0Rows.map Grid.ofRows
private theorem box14881_14_gram14_run0_eq : (box14881_14_gram12_right.bind (run row14881Orientation.signs 8 0x321021303210213032102130321021b0)) = box14881_14_gram14_run0 := by decide +kernel

private theorem box14881_14_gram14_run : box14881_14_gram12_right.bind (run row14881Orientation.signs 8 0x321021303210213032102130321021b0) = box14881_14_gram14_run0 :=
  box14881_14_gram14_run0_eq

private def box14881_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram14_run0 0 0 3 11 (-105195616704927) false).map Grid.toRows)
private def box14881_14_gram14_left : Option (Grid 12) := box14881_14_gram14_leftRows.map Grid.ofRows
private theorem box14881_14_gram14_left_eq : splitChild? row14881Orientation.signs box14881_14_gram14_run0 0 0 3 11 (-105195616704927) false = box14881_14_gram14_left := by decide +kernel

private def box14881_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram14_run0 0 0 3 11 (-105195616704927) true).map Grid.toRows)
private def box14881_14_gram14_right : Option (Grid 12) := box14881_14_gram14_rightRows.map Grid.ofRows
private theorem box14881_14_gram14_right_eq : splitChild? row14881Orientation.signs box14881_14_gram14_run0 0 0 3 11 (-105195616704927) true = box14881_14_gram14_right := by decide +kernel

private def box14881_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram14_left.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a932b882b596756375b2536592408194b084b092b032b09480b253b052321096b795b39783b0838073507321b075b853b8928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_14_gram15_run0 : Option (Grid 12) := box14881_14_gram15_run0Rows.map Grid.ofRows
private theorem box14881_14_gram15_run0_eq : (box14881_14_gram14_left.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a932b882b596756375b2536592408194b084b092b032b09480b253b052321096b795b39783b0838073507321b075b853b8928587b395b392b3b093b983b07343b1)) = box14881_14_gram15_run0 := by decide +kernel

private def box14881_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram15_run0.bind (run row14881Orientation.signs 15 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a9))).map Grid.toRows)
private def box14881_14_gram15_run32 : Option (Grid 12) := box14881_14_gram15_run32Rows.map Grid.ofRows
private theorem box14881_14_gram15_run32_eq : (box14881_14_gram15_run0.bind (run row14881Orientation.signs 15 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a9)) = box14881_14_gram15_run32 := by decide +kernel

private theorem box14881_14_gram15_run : box14881_14_gram14_left.bind (run row14881Orientation.signs 47 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a932b882b596756375b2536592408194b084b092b032b09480b253b052321096b795b39783b0838073507321b075b853b8928587b395b392b3b093b983b07343b1) = box14881_14_gram15_run32 :=
  run_from_eq row14881Orientation.signs 32 15 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a932b882b596756375b2536592408194b084b092b032b09480b253b052321096b795b39783b0838073507321b075b853b8928587b395b392b3b093b983b07343b1 box14881_14_gram15_run0_eq (box14881_14_gram15_run32_eq)

def box14881_14_gram15 : Tree 12 := .close 47 0x42a994a6a296967596a492b36532643242b194b092b042b032b0213064a932b882b596756375b2536592408194b084b092b032b09480b253b052321096b795b39783b0838073507321b075b853b8928587b395b392b3b093b983b07343b1
private theorem box14881_14_gram15_checked : box14881_14_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram15_run (by decide +kernel)

private def box14881_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram14_right.bind (run row14881Orientation.signs 32 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081408132b021b09480637590b3819391735073b2536592b052b081408192b032b096b7639795b375b392b3978380735073b25375b853b8928587b395b3b983b073))).map Grid.toRows)
private def box14881_14_gram16_run0 : Option (Grid 12) := box14881_14_gram16_run0Rows.map Grid.ofRows
private theorem box14881_14_gram16_run0_eq : (box14881_14_gram14_right.bind (run row14881Orientation.signs 32 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081408132b021b09480637590b3819391735073b2536592b052b081408192b032b096b7639795b375b392b3978380735073b25375b853b8928587b395b3b983b073)) = box14881_14_gram16_run0 := by decide +kernel

private def box14881_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram16_run0.bind (run row14881Orientation.signs 28 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081))).map Grid.toRows)
private def box14881_14_gram16_run32 : Option (Grid 12) := box14881_14_gram16_run32Rows.map Grid.ofRows
private theorem box14881_14_gram16_run32_eq : (box14881_14_gram16_run0.bind (run row14881Orientation.signs 28 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081)) = box14881_14_gram16_run32 := by decide +kernel

private theorem box14881_14_gram16_run : box14881_14_gram14_right.bind (run row14881Orientation.signs 60 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081408132b021b09480637590b3819391735073b2536592b052b081408192b032b096b7639795b375b392b3978380735073b25375b853b8928587b395b3b983b073) = box14881_14_gram16_run32 :=
  run_from_eq row14881Orientation.signs 32 28 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081408132b021b09480637590b3819391735073b2536592b052b081408192b032b096b7639795b375b392b3978380735073b25375b853b8928587b395b3b983b073 box14881_14_gram16_run0_eq (box14881_14_gram16_run32_eq)

def box14881_14_gram16 : Tree 12 := .close 60 0x426343b24362634242b132b0213064a932b896b782b56375b653b25343b2653242b194b042b032b0213032b882b56375b253b0526532b081408132b021b09480637590b3819391735073b2536592b052b081408192b032b096b7639795b375b392b3978380735073b25375b853b8928587b395b3b983b073
private theorem box14881_14_gram16_checked : box14881_14_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram16_run (by decide +kernel)

def box14881_14_gram14 : Tree 12 := .split 8 0x321021303210213032102130321021b0 3 11 (-105195616704927) box14881_14_gram15 box14881_14_gram16
private theorem box14881_14_gram14_checked : box14881_14_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram14_run box14881_14_gram14_left_eq box14881_14_gram14_right_eq box14881_14_gram15_checked box14881_14_gram16_checked

def box14881_14_gram12 : Tree 12 := .split 10 0xb08181939173b09770939783807353b887b3b983 1 11 (82792050418724) box14881_14_gram13 box14881_14_gram14
private theorem box14881_14_gram12_checked : box14881_14_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram12_run box14881_14_gram12_left_eq box14881_14_gram12_right_eq box14881_14_gram13_checked box14881_14_gram14_checked

def box14881_14_gram8 : Tree 12 := .split 0 0x0 3 11 (-114662326253798) box14881_14_gram9 box14881_14_gram12
private theorem box14881_14_gram8_checked : box14881_14_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram8_run box14881_14_gram8_left_eq box14881_14_gram8_right_eq box14881_14_gram9_checked box14881_14_gram12_checked

def box14881_14_gram6 : Tree 12 := .split 0 0x0 1 11 (64787487698719) box14881_14_gram7 box14881_14_gram8
private theorem box14881_14_gram6_checked : box14881_14_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram6_run box14881_14_gram6_left_eq box14881_14_gram6_right_eq box14881_14_gram7_checked box14881_14_gram8_checked

private def box14881_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram5_right.bind (run row14881Orientation.signs 8 0xb193b983b397b097978387b3b983b397))).map Grid.toRows)
private def box14881_14_gram17_run0 : Option (Grid 12) := box14881_14_gram17_run0Rows.map Grid.ofRows
private theorem box14881_14_gram17_run0_eq : (box14881_14_gram5_right.bind (run row14881Orientation.signs 8 0xb193b983b397b097978387b3b983b397)) = box14881_14_gram17_run0 := by decide +kernel

private theorem box14881_14_gram17_run : box14881_14_gram5_right.bind (run row14881Orientation.signs 8 0xb193b983b397b097978387b3b983b397) = box14881_14_gram17_run0 :=
  box14881_14_gram17_run0_eq

private def box14881_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram17_run0 0 0 3 11 (-78492931115791) false).map Grid.toRows)
private def box14881_14_gram17_left : Option (Grid 12) := box14881_14_gram17_leftRows.map Grid.ofRows
private theorem box14881_14_gram17_left_eq : splitChild? row14881Orientation.signs box14881_14_gram17_run0 0 0 3 11 (-78492931115791) false = box14881_14_gram17_left := by decide +kernel

private def box14881_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram17_run0 0 0 3 11 (-78492931115791) true).map Grid.toRows)
private def box14881_14_gram17_right : Option (Grid 12) := box14881_14_gram17_rightRows.map Grid.ofRows
private theorem box14881_14_gram17_right_eq : splitChild? row14881Orientation.signs box14881_14_gram17_run0 0 0 3 11 (-78492931115791) true = box14881_14_gram17_right := by decide +kernel

private def box14881_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram17_left.bind (run row14881Orientation.signs 6 0x53b896b7928595b3b093b983))).map Grid.toRows)
private def box14881_14_gram18_run0 : Option (Grid 12) := box14881_14_gram18_run0Rows.map Grid.ofRows
private theorem box14881_14_gram18_run0_eq : (box14881_14_gram17_left.bind (run row14881Orientation.signs 6 0x53b896b7928595b3b093b983)) = box14881_14_gram18_run0 := by decide +kernel

private theorem box14881_14_gram18_run : box14881_14_gram17_left.bind (run row14881Orientation.signs 6 0x53b896b7928595b3b093b983) = box14881_14_gram18_run0 :=
  box14881_14_gram18_run0_eq

private def box14881_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram18_run0 0 0 1 11 (87889335993433) false).map Grid.toRows)
private def box14881_14_gram18_left : Option (Grid 12) := box14881_14_gram18_leftRows.map Grid.ofRows
private theorem box14881_14_gram18_left_eq : splitChild? row14881Orientation.signs box14881_14_gram18_run0 0 0 1 11 (87889335993433) false = box14881_14_gram18_left := by decide +kernel

private def box14881_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram18_run0 0 0 1 11 (87889335993433) true).map Grid.toRows)
private def box14881_14_gram18_right : Option (Grid 12) := box14881_14_gram18_rightRows.map Grid.ofRows
private theorem box14881_14_gram18_right_eq : splitChild? row14881Orientation.signs box14881_14_gram18_run0 0 0 1 11 (87889335993433) true = box14881_14_gram18_right := by decide +kernel

private def box14881_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram18_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_14_gram19_run0 : Option (Grid 12) := box14881_14_gram19_run0Rows.map Grid.ofRows
private theorem box14881_14_gram19_run0_eq : (box14881_14_gram18_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_14_gram19_run0 := by decide +kernel

private theorem box14881_14_gram19_run : box14881_14_gram18_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_14_gram19_run0 :=
  box14881_14_gram19_run0_eq

def box14881_14_gram19 : Tree 12 := .close 2 0xb081b031
private theorem box14881_14_gram19_checked : box14881_14_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram19_run (by decide +kernel)

private def box14881_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram18_right.bind (run row14881Orientation.signs 12 0x659292b0b25332b0b25332102130321021b051b8b097b081))).map Grid.toRows)
private def box14881_14_gram20_run0 : Option (Grid 12) := box14881_14_gram20_run0Rows.map Grid.ofRows
private theorem box14881_14_gram20_run0_eq : (box14881_14_gram18_right.bind (run row14881Orientation.signs 12 0x659292b0b25332b0b25332102130321021b051b8b097b081)) = box14881_14_gram20_run0 := by decide +kernel

private theorem box14881_14_gram20_run : box14881_14_gram18_right.bind (run row14881Orientation.signs 12 0x659292b0b25332b0b25332102130321021b051b8b097b081) = box14881_14_gram20_run0 :=
  box14881_14_gram20_run0_eq

private def box14881_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram20_run0 0 0 3 11 (-87110919135924) false).map Grid.toRows)
private def box14881_14_gram20_left : Option (Grid 12) := box14881_14_gram20_leftRows.map Grid.ofRows
private theorem box14881_14_gram20_left_eq : splitChild? row14881Orientation.signs box14881_14_gram20_run0 0 0 3 11 (-87110919135924) false = box14881_14_gram20_left := by decide +kernel

private def box14881_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram20_run0 0 0 3 11 (-87110919135924) true).map Grid.toRows)
private def box14881_14_gram20_right : Option (Grid 12) := box14881_14_gram20_rightRows.map Grid.ofRows
private theorem box14881_14_gram20_right_eq : splitChild? row14881Orientation.signs box14881_14_gram20_run0 0 0 3 11 (-87110919135924) true = box14881_14_gram20_right := by decide +kernel

private def box14881_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram20_left.bind (run row14881Orientation.signs 32 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532603242b140b1b08194b042b032b021b09480637595b375b3978380735073b2536592615292b032b053b896b7639797b387b395b392b3b983b073b25332b02130))).map Grid.toRows)
private def box14881_14_gram21_run0 : Option (Grid 12) := box14881_14_gram21_run0Rows.map Grid.ofRows
private theorem box14881_14_gram21_run0_eq : (box14881_14_gram20_left.bind (run row14881Orientation.signs 32 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532603242b140b1b08194b042b032b021b09480637595b375b3978380735073b2536592615292b032b053b896b7639797b387b395b392b3b983b073b25332b02130)) = box14881_14_gram21_run0 := by decide +kernel

private def box14881_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram21_run0.bind (run row14881Orientation.signs 28 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532))).map Grid.toRows)
private def box14881_14_gram21_run32 : Option (Grid 12) := box14881_14_gram21_run32Rows.map Grid.ofRows
private theorem box14881_14_gram21_run32_eq : (box14881_14_gram21_run0.bind (run row14881Orientation.signs 28 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532)) = box14881_14_gram21_run32 := by decide +kernel

private theorem box14881_14_gram21_run : box14881_14_gram20_left.bind (run row14881Orientation.signs 60 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532603242b140b1b08194b042b032b021b09480637595b375b3978380735073b2536592615292b032b053b896b7639797b387b395b392b3b983b073b25332b02130) = box14881_14_gram21_run32 :=
  run_from_eq row14881Orientation.signs 32 28 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532603242b140b1b08194b042b032b021b09480637595b375b3978380735073b2536592615292b032b053b896b7639797b387b395b392b3b983b073b25332b02130 box14881_14_gram21_run0_eq (box14881_14_gram21_run32_eq)

def box14881_14_gram21 : Tree 12 := .close 60 0x217661b4b65372536532b67164a996b761b794a69675637561b4b6536532643294b032b0618064a996b786b76375b653b25343b260526532603242b140b1b08194b042b032b021b09480637595b375b3978380735073b2536592615292b032b053b896b7639797b387b395b392b3b983b073b25332b02130
private theorem box14881_14_gram21_checked : box14881_14_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram21_run (by decide +kernel)

private def box14881_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram20_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram22_run0 : Option (Grid 12) := box14881_14_gram22_run0Rows.map Grid.ofRows
private theorem box14881_14_gram22_run0_eq : (box14881_14_gram20_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram22_run0 := by decide +kernel

private theorem box14881_14_gram22_run : box14881_14_gram20_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram22_run0 :=
  box14881_14_gram22_run0_eq

def box14881_14_gram22 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram22_checked : box14881_14_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram22_run (by decide +kernel)

def box14881_14_gram20 : Tree 12 := .split 12 0x659292b0b25332b0b25332102130321021b051b8b097b081 3 11 (-87110919135924) box14881_14_gram21 box14881_14_gram22
private theorem box14881_14_gram20_checked : box14881_14_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram20_run box14881_14_gram20_left_eq box14881_14_gram20_right_eq box14881_14_gram21_checked box14881_14_gram22_checked

def box14881_14_gram18 : Tree 12 := .split 6 0x53b896b7928595b3b093b983 1 11 (87889335993433) box14881_14_gram19 box14881_14_gram20
private theorem box14881_14_gram18_checked : box14881_14_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram18_run box14881_14_gram18_left_eq box14881_14_gram18_right_eq box14881_14_gram19_checked box14881_14_gram20_checked

private def box14881_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram17_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031))).map Grid.toRows)
private def box14881_14_gram23_run0 : Option (Grid 12) := box14881_14_gram23_run0Rows.map Grid.ofRows
private theorem box14881_14_gram23_run0_eq : (box14881_14_gram17_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031)) = box14881_14_gram23_run0 := by decide +kernel

private theorem box14881_14_gram23_run : box14881_14_gram17_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031) = box14881_14_gram23_run0 :=
  box14881_14_gram23_run0_eq

def box14881_14_gram23 : Tree 12 := .close 4 0x807380b170b1b031
private theorem box14881_14_gram23_checked : box14881_14_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram23_run (by decide +kernel)

def box14881_14_gram17 : Tree 12 := .split 8 0xb193b983b397b097978387b3b983b397 3 11 (-78492931115791) box14881_14_gram18 box14881_14_gram23
private theorem box14881_14_gram17_checked : box14881_14_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram17_run box14881_14_gram17_left_eq box14881_14_gram17_right_eq box14881_14_gram18_checked box14881_14_gram23_checked

def box14881_14_gram5 : Tree 12 := .split 0 0x0 3 11 (-95728907156056) box14881_14_gram6 box14881_14_gram17
theorem box14881_14_gram5_checked : box14881_14_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram5_run box14881_14_gram5_left_eq box14881_14_gram5_right_eq box14881_14_gram6_checked box14881_14_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
