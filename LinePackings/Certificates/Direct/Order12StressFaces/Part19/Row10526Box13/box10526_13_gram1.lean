module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box13.Bounds

/-! # Gram checks for row 10526 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10526_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram0_left.bind (run row10526Orientation.signs 12 0xb183b3744380904140314380648775b4b174817443714031))).map Grid.toRows)
private def box10526_13_gram1_run0 : Option (Grid 12) := box10526_13_gram1_run0Rows.map Grid.ofRows
private theorem box10526_13_gram1_run0_eq : (box10526_13_gram0_left.bind (run row10526Orientation.signs 12 0xb183b3744380904140314380648775b4b174817443714031)) = box10526_13_gram1_run0 := by decide +kernel

private theorem box10526_13_gram1_run : box10526_13_gram0_left.bind (run row10526Orientation.signs 12 0xb183b3744380904140314380648775b4b174817443714031) = box10526_13_gram1_run0 :=
  box10526_13_gram1_run0_eq

private def box10526_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_13_gram1_run0 0 0 3 4 (85419094348807) false).map Grid.toRows)
private def box10526_13_gram1_left : Option (Grid 12) := box10526_13_gram1_leftRows.map Grid.ofRows
private theorem box10526_13_gram1_left_eq : splitChild? row10526Orientation.signs box10526_13_gram1_run0 0 0 3 4 (85419094348807) false = box10526_13_gram1_left := by decide +kernel

private def box10526_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_13_gram1_run0 0 0 3 4 (85419094348807) true).map Grid.toRows)
private def box10526_13_gram1_right : Option (Grid 12) := box10526_13_gram1_rightRows.map Grid.ofRows
private theorem box10526_13_gram1_right_eq : splitChild? row10526Orientation.signs box10526_13_gram1_run0 0 0 3 4 (85419094348807) true = box10526_13_gram1_right := by decide +kernel

private def box10526_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram1_left.bind (run row10526Orientation.signs 32 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40b374b043a04380436032b471403143803260804360324380a09791b471b490b470b4ba94769461846084a974b0747083408387438143b043804374b1b4714031))).map Grid.toRows)
private def box10526_13_gram2_run0 : Option (Grid 12) := box10526_13_gram2_run0Rows.map Grid.ofRows
private theorem box10526_13_gram2_run0_eq : (box10526_13_gram1_left.bind (run row10526Orientation.signs 32 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40b374b043a04380436032b471403143803260804360324380a09791b471b490b470b4ba94769461846084a974b0747083408387438143b043804374b1b4714031)) = box10526_13_gram2_run0 := by decide +kernel

private def box10526_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram2_run0.bind (run row10526Orientation.signs 32 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40))).map Grid.toRows)
private def box10526_13_gram2_run32 : Option (Grid 12) := box10526_13_gram2_run32Rows.map Grid.ofRows
private theorem box10526_13_gram2_run32_eq : (box10526_13_gram2_run0.bind (run row10526Orientation.signs 32 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40)) = box10526_13_gram2_run32 := by decide +kernel

private def box10526_13_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram2_run32.bind (run row10526Orientation.signs 9 0x63b8b6a7a68791b471b470b4ba94a694a974))).map Grid.toRows)
private def box10526_13_gram2_run64 : Option (Grid 12) := box10526_13_gram2_run64Rows.map Grid.ofRows
private theorem box10526_13_gram2_run64_eq : (box10526_13_gram2_run32.bind (run row10526Orientation.signs 9 0x63b8b6a7a68791b471b470b4ba94a694a974)) = box10526_13_gram2_run64 := by decide +kernel

private theorem box10526_13_gram2_run : box10526_13_gram1_left.bind (run row10526Orientation.signs 73 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40b374b043a04380436032b471403143803260804360324380a09791b471b490b470b4ba94769461846084a974b0747083408387438143b043804374b1b4714031) = box10526_13_gram2_run64 :=
  run_from_eq row10526Orientation.signs 32 41 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40b374b043a04380436032b471403143803260804360324380a09791b471b490b470b4ba94769461846084a974b0747083408387438143b043804374b1b4714031 box10526_13_gram2_run0_eq (run_from_eq row10526Orientation.signs 32 9 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40 box10526_13_gram2_run32_eq (box10526_13_gram2_run64_eq))

private def box10526_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_13_gram2_run64 0 0 4 7 (-130314169416499) false).map Grid.toRows)
private def box10526_13_gram2_left : Option (Grid 12) := box10526_13_gram2_leftRows.map Grid.ofRows
private theorem box10526_13_gram2_left_eq : splitChild? row10526Orientation.signs box10526_13_gram2_run64 0 0 4 7 (-130314169416499) false = box10526_13_gram2_left := by decide +kernel

private def box10526_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_13_gram2_run64 0 0 4 7 (-130314169416499) true).map Grid.toRows)
private def box10526_13_gram2_right : Option (Grid 12) := box10526_13_gram2_rightRows.map Grid.ofRows
private theorem box10526_13_gram2_right_eq : splitChild? row10526Orientation.signs box10526_13_gram2_run64 0 0 4 7 (-130314169416499) true = box10526_13_gram2_right := by decide +kernel

private def box10526_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174))).map Grid.toRows)
private def box10526_13_gram3_run0 : Option (Grid 12) := box10526_13_gram3_run0Rows.map Grid.ofRows
private theorem box10526_13_gram3_run0_eq : (box10526_13_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174)) = box10526_13_gram3_run0 := by decide +kernel

private theorem box10526_13_gram3_run : box10526_13_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174) = box10526_13_gram3_run0 :=
  box10526_13_gram3_run0_eq

def box10526_13_gram3 : Tree 12 := .close 3 0xb831b374b174
private theorem box10526_13_gram3_checked : box10526_13_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_13_gram3_run (by decide +kernel)

private def box10526_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram2_right.bind (run row10526Orientation.signs 32 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a771b491a4ba94a6946184608465a36483b643a0437691b471ba4063b861b8a3b7a1b7b9a7b6a795a754a771b4ba94a6946184a974b0746483b64376916170ba40))).map Grid.toRows)
private def box10526_13_gram4_run0 : Option (Grid 12) := box10526_13_gram4_run0Rows.map Grid.ofRows
private theorem box10526_13_gram4_run0_eq : (box10526_13_gram2_right.bind (run row10526Orientation.signs 32 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a771b491a4ba94a6946184608465a36483b643a0437691b471ba4063b861b8a3b7a1b7b9a7b6a795a754a771b4ba94a6946184a974b0746483b64376916170ba40)) = box10526_13_gram4_run0 := by decide +kernel

private def box10526_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram4_run0.bind (run row10526Orientation.signs 32 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a7))).map Grid.toRows)
private def box10526_13_gram4_run32 : Option (Grid 12) := box10526_13_gram4_run32Rows.map Grid.ofRows
private theorem box10526_13_gram4_run32_eq : (box10526_13_gram4_run0.bind (run row10526Orientation.signs 32 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a7)) = box10526_13_gram4_run32 := by decide +kernel

private def box10526_13_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram4_run32.bind (run row10526Orientation.signs 32 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a143))).map Grid.toRows)
private def box10526_13_gram4_run64 : Option (Grid 12) := box10526_13_gram4_run64Rows.map Grid.ofRows
private theorem box10526_13_gram4_run64_eq : (box10526_13_gram4_run32.bind (run row10526Orientation.signs 32 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a143)) = box10526_13_gram4_run64 := by decide +kernel

private def box10526_13_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram4_run64.bind (run row10526Orientation.signs 15 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7))).map Grid.toRows)
private def box10526_13_gram4_run96 : Option (Grid 12) := box10526_13_gram4_run96Rows.map Grid.ofRows
private theorem box10526_13_gram4_run96_eq : (box10526_13_gram4_run64.bind (run row10526Orientation.signs 15 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7)) = box10526_13_gram4_run96 := by decide +kernel

private theorem box10526_13_gram4_run : box10526_13_gram2_right.bind (run row10526Orientation.signs 111 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a771b491a4ba94a6946184608465a36483b643a0437691b471ba4063b861b8a3b7a1b7b9a7b6a795a754a771b4ba94a6946184a974b0746483b64376916170ba40) = box10526_13_gram4_run96 :=
  run_from_eq row10526Orientation.signs 32 79 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a771b491a4ba94a6946184608465a36483b643a0437691b471ba4063b861b8a3b7a1b7b9a7b6a795a754a771b4ba94a6946184a974b0746483b64376916170ba40 box10526_13_gram4_run0_eq (run_from_eq row10526Orientation.signs 32 47 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a7 box10526_13_gram4_run32_eq (run_from_eq row10526Orientation.signs 32 15 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a143 box10526_13_gram4_run64_eq (box10526_13_gram4_run96_eq)))

def box10526_13_gram4 : Tree 12 := .close 111 0xa05454a3a0635062605240b154b0b4a0b480ba50534063b860b8a3b7b6a7a0b5b0a553b450b4a694b05465a354a36483b643a0435062ba917691534063b861b8a3b7b6a7a19753b450b491a4ba94a6946184608465a354a36483b643a14350627691b471534050b963b861b8a3b7b9a7b6a795b471b490a4ba94a6946184608465a354a36483b643a043506290b17691b471ba4063b861b8a3b7b9a7b6a771b491a4ba94a6946184608465a36483b643a0437691b471ba4063b861b8a3b7a1b7b9a7b6a795a754a771b4ba94a6946184a974b0746483b64376916170ba40
private theorem box10526_13_gram4_checked : box10526_13_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box10526_13_gram4_run (by decide +kernel)

def box10526_13_gram2 : Tree 12 := .split 73 0x63b8b6a7a68791b471b470b4ba94a694a974b374b18370838743b6438143b043a043603274b17691b4714031438061703260a3b753b791b471b470b461846084b3746483b18370838743769140314380ba40b374b043a04380436032b471403143803260804360324380a09791b471b490b470b4ba94769461846084a974b0747083408387438143b043804374b1b4714031 4 7 (-130314169416499) box10526_13_gram3 box10526_13_gram4
private theorem box10526_13_gram2_checked : box10526_13_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_13_gram2_run box10526_13_gram2_left_eq box10526_13_gram2_right_eq box10526_13_gram3_checked box10526_13_gram4_checked

private def box10526_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_13_gram1_right.bind (run row10526Orientation.signs 1 0xb374))).map Grid.toRows)
private def box10526_13_gram5_run0 : Option (Grid 12) := box10526_13_gram5_run0Rows.map Grid.ofRows
private theorem box10526_13_gram5_run0_eq : (box10526_13_gram1_right.bind (run row10526Orientation.signs 1 0xb374)) = box10526_13_gram5_run0 := by decide +kernel

private theorem box10526_13_gram5_run : box10526_13_gram1_right.bind (run row10526Orientation.signs 1 0xb374) = box10526_13_gram5_run0 :=
  box10526_13_gram5_run0_eq

def box10526_13_gram5 : Tree 12 := .close 1 0xb374
private theorem box10526_13_gram5_checked : box10526_13_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_13_gram5_run (by decide +kernel)

def box10526_13_gram1 : Tree 12 := .split 12 0xb183b3744380904140314380648775b4b174817443714031 3 4 (85419094348807) box10526_13_gram2 box10526_13_gram5
theorem box10526_13_gram1_checked : box10526_13_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_13_gram1_run box10526_13_gram1_left_eq box10526_13_gram1_right_eq box10526_13_gram2_checked box10526_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
