module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_4_gram2_run0 : Option (Grid 12) := box18909_4_gram2_run0Rows.map Grid.ofRows
private theorem box18909_4_gram2_run0_eq : (box18909_4_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_4_gram2_run0 := by decide +kernel

private theorem box18909_4_gram2_run : box18909_4_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_4_gram2_run0 :=
  box18909_4_gram2_run0_eq

private def box18909_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram2_run0 0 0 5 9 (7787739462142) false).map Grid.toRows)
private def box18909_4_gram2_left : Option (Grid 12) := box18909_4_gram2_leftRows.map Grid.ofRows
private theorem box18909_4_gram2_left_eq : splitChild? row18909Orientation.signs box18909_4_gram2_run0 0 0 5 9 (7787739462142) false = box18909_4_gram2_left := by decide +kernel

private def box18909_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram2_run0 0 0 5 9 (7787739462142) true).map Grid.toRows)
private def box18909_4_gram2_right : Option (Grid 12) := box18909_4_gram2_rightRows.map Grid.ofRows
private theorem box18909_4_gram2_right_eq : splitChild? row18909Orientation.signs box18909_4_gram2_run0 0 0 5 9 (7787739462142) true = box18909_4_gram2_right := by decide +kernel

private def box18909_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram2_left.bind (run row18909Orientation.signs 6 0x503153919153539191539351))).map Grid.toRows)
private def box18909_4_gram3_run0 : Option (Grid 12) := box18909_4_gram3_run0Rows.map Grid.ofRows
private theorem box18909_4_gram3_run0_eq : (box18909_4_gram2_left.bind (run row18909Orientation.signs 6 0x503153919153539191539351)) = box18909_4_gram3_run0 := by decide +kernel

private theorem box18909_4_gram3_run : box18909_4_gram2_left.bind (run row18909Orientation.signs 6 0x503153919153539191539351) = box18909_4_gram3_run0 :=
  box18909_4_gram3_run0_eq

private def box18909_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram3_run0 0 0 5 9 (-15188399123219) false).map Grid.toRows)
private def box18909_4_gram3_left : Option (Grid 12) := box18909_4_gram3_leftRows.map Grid.ofRows
private theorem box18909_4_gram3_left_eq : splitChild? row18909Orientation.signs box18909_4_gram3_run0 0 0 5 9 (-15188399123219) false = box18909_4_gram3_left := by decide +kernel

private def box18909_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram3_run0 0 0 5 9 (-15188399123219) true).map Grid.toRows)
private def box18909_4_gram3_right : Option (Grid 12) := box18909_4_gram3_rightRows.map Grid.ofRows
private theorem box18909_4_gram3_right_eq : splitChild? row18909Orientation.signs box18909_4_gram3_run0 0 0 5 9 (-15188399123219) true = box18909_4_gram3_right := by decide +kernel

private def box18909_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram3_left.bind (run row18909Orientation.signs 5 0x30626352605265939351))).map Grid.toRows)
private def box18909_4_gram4_run0 : Option (Grid 12) := box18909_4_gram4_run0Rows.map Grid.ofRows
private theorem box18909_4_gram4_run0_eq : (box18909_4_gram3_left.bind (run row18909Orientation.signs 5 0x30626352605265939351)) = box18909_4_gram4_run0 := by decide +kernel

private theorem box18909_4_gram4_run : box18909_4_gram3_left.bind (run row18909Orientation.signs 5 0x30626352605265939351) = box18909_4_gram4_run0 :=
  box18909_4_gram4_run0_eq

def box18909_4_gram4 : Tree 12 := .close 5 0x30626352605265939351
private theorem box18909_4_gram4_checked : box18909_4_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram4_run (by decide +kernel)

private def box18909_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram3_right.bind (run row18909Orientation.signs 2 0x32102153))).map Grid.toRows)
private def box18909_4_gram5_run0 : Option (Grid 12) := box18909_4_gram5_run0Rows.map Grid.ofRows
private theorem box18909_4_gram5_run0_eq : (box18909_4_gram3_right.bind (run row18909Orientation.signs 2 0x32102153)) = box18909_4_gram5_run0 := by decide +kernel

private theorem box18909_4_gram5_run : box18909_4_gram3_right.bind (run row18909Orientation.signs 2 0x32102153) = box18909_4_gram5_run0 :=
  box18909_4_gram5_run0_eq

private def box18909_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram5_run0 0 0 1 9 (39394556859394) false).map Grid.toRows)
private def box18909_4_gram5_left : Option (Grid 12) := box18909_4_gram5_leftRows.map Grid.ofRows
private theorem box18909_4_gram5_left_eq : splitChild? row18909Orientation.signs box18909_4_gram5_run0 0 0 1 9 (39394556859394) false = box18909_4_gram5_left := by decide +kernel

private def box18909_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram5_run0 0 0 1 9 (39394556859394) true).map Grid.toRows)
private def box18909_4_gram5_right : Option (Grid 12) := box18909_4_gram5_rightRows.map Grid.ofRows
private theorem box18909_4_gram5_right_eq : splitChild? row18909Orientation.signs box18909_4_gram5_run0 0 0 1 9 (39394556859394) true = box18909_4_gram5_right := by decide +kernel

private def box18909_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram5_left.bind (run row18909Orientation.signs 19 0x6052653265916031321021966395619592536152653250316390213032106194215353919051))).map Grid.toRows)
private def box18909_4_gram6_run0 : Option (Grid 12) := box18909_4_gram6_run0Rows.map Grid.ofRows
private theorem box18909_4_gram6_run0_eq : (box18909_4_gram5_left.bind (run row18909Orientation.signs 19 0x6052653265916031321021966395619592536152653250316390213032106194215353919051)) = box18909_4_gram6_run0 := by decide +kernel

private theorem box18909_4_gram6_run : box18909_4_gram5_left.bind (run row18909Orientation.signs 19 0x6052653265916031321021966395619592536152653250316390213032106194215353919051) = box18909_4_gram6_run0 :=
  box18909_4_gram6_run0_eq

def box18909_4_gram6 : Tree 12 := .close 19 0x6052653265916031321021966395619592536152653250316390213032106194215353919051
private theorem box18909_4_gram6_checked : box18909_4_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram6_run (by decide +kernel)

private def box18909_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253215353919351))).map Grid.toRows)
private def box18909_4_gram7_run0 : Option (Grid 12) := box18909_4_gram7_run0Rows.map Grid.ofRows
private theorem box18909_4_gram7_run0_eq : (box18909_4_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253215353919351)) = box18909_4_gram7_run0 := by decide +kernel

private theorem box18909_4_gram7_run : box18909_4_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253215353919351) = box18909_4_gram7_run0 :=
  box18909_4_gram7_run0_eq

def box18909_4_gram7 : Tree 12 := .close 6 0x312032969253215353919351
private theorem box18909_4_gram7_checked : box18909_4_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram7_run (by decide +kernel)

def box18909_4_gram5 : Tree 12 := .split 2 0x32102153 1 9 (39394556859394) box18909_4_gram6 box18909_4_gram7
private theorem box18909_4_gram5_checked : box18909_4_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram5_run box18909_4_gram5_left_eq box18909_4_gram5_right_eq box18909_4_gram6_checked box18909_4_gram7_checked

def box18909_4_gram3 : Tree 12 := .split 6 0x503153919153539191539351 5 9 (-15188399123219) box18909_4_gram4 box18909_4_gram5
private theorem box18909_4_gram3_checked : box18909_4_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram3_run box18909_4_gram3_left_eq box18909_4_gram3_right_eq box18909_4_gram4_checked box18909_4_gram5_checked

private def box18909_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram2_right.bind (run row18909Orientation.signs 1 0x9153))).map Grid.toRows)
private def box18909_4_gram8_run0 : Option (Grid 12) := box18909_4_gram8_run0Rows.map Grid.ofRows
private theorem box18909_4_gram8_run0_eq : (box18909_4_gram2_right.bind (run row18909Orientation.signs 1 0x9153)) = box18909_4_gram8_run0 := by decide +kernel

private theorem box18909_4_gram8_run : box18909_4_gram2_right.bind (run row18909Orientation.signs 1 0x9153) = box18909_4_gram8_run0 :=
  box18909_4_gram8_run0_eq

private def box18909_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram8_run0 0 0 1 9 (62531766737691) false).map Grid.toRows)
private def box18909_4_gram8_left : Option (Grid 12) := box18909_4_gram8_leftRows.map Grid.ofRows
private theorem box18909_4_gram8_left_eq : splitChild? row18909Orientation.signs box18909_4_gram8_run0 0 0 1 9 (62531766737691) false = box18909_4_gram8_left := by decide +kernel

private def box18909_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram8_run0 0 0 1 9 (62531766737691) true).map Grid.toRows)
private def box18909_4_gram8_right : Option (Grid 12) := box18909_4_gram8_rightRows.map Grid.ofRows
private theorem box18909_4_gram8_right_eq : splitChild? row18909Orientation.signs box18909_4_gram8_run0 0 0 1 9 (62531766737691) true = box18909_4_gram8_right := by decide +kernel

private def box18909_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391))).map Grid.toRows)
private def box18909_4_gram9_run0 : Option (Grid 12) := box18909_4_gram9_run0Rows.map Grid.ofRows
private theorem box18909_4_gram9_run0_eq : (box18909_4_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391)) = box18909_4_gram9_run0 := by decide +kernel

private theorem box18909_4_gram9_run : box18909_4_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391) = box18909_4_gram9_run0 :=
  box18909_4_gram9_run0_eq

private def box18909_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram9_run0 0 0 3 9 (-137046028098592) false).map Grid.toRows)
private def box18909_4_gram9_left : Option (Grid 12) := box18909_4_gram9_leftRows.map Grid.ofRows
private theorem box18909_4_gram9_left_eq : splitChild? row18909Orientation.signs box18909_4_gram9_run0 0 0 3 9 (-137046028098592) false = box18909_4_gram9_left := by decide +kernel

private def box18909_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram9_run0 0 0 3 9 (-137046028098592) true).map Grid.toRows)
private def box18909_4_gram9_right : Option (Grid 12) := box18909_4_gram9_rightRows.map Grid.ofRows
private theorem box18909_4_gram9_right_eq : splitChild? row18909Orientation.signs box18909_4_gram9_run0 0 0 3 9 (-137046028098592) true = box18909_4_gram9_right := by decide +kernel

private def box18909_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram9_left.bind (run row18909Orientation.signs 8 0x819393516397a1757593539198319531))).map Grid.toRows)
private def box18909_4_gram10_run0 : Option (Grid 12) := box18909_4_gram10_run0Rows.map Grid.ofRows
private theorem box18909_4_gram10_run0_eq : (box18909_4_gram9_left.bind (run row18909Orientation.signs 8 0x819393516397a1757593539198319531)) = box18909_4_gram10_run0 := by decide +kernel

private theorem box18909_4_gram10_run : box18909_4_gram9_left.bind (run row18909Orientation.signs 8 0x819393516397a1757593539198319531) = box18909_4_gram10_run0 :=
  box18909_4_gram10_run0_eq

private def box18909_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram10_run0 0 0 1 9 (40218353332800) false).map Grid.toRows)
private def box18909_4_gram10_left : Option (Grid 12) := box18909_4_gram10_leftRows.map Grid.ofRows
private theorem box18909_4_gram10_left_eq : splitChild? row18909Orientation.signs box18909_4_gram10_run0 0 0 1 9 (40218353332800) false = box18909_4_gram10_left := by decide +kernel

private def box18909_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram10_run0 0 0 1 9 (40218353332800) true).map Grid.toRows)
private def box18909_4_gram10_right : Option (Grid 12) := box18909_4_gram10_rightRows.map Grid.ofRows
private theorem box18909_4_gram10_right_eq : splitChild? row18909Orientation.signs box18909_4_gram10_run0 0 0 1 9 (40218353332800) true = box18909_4_gram10_right := by decide +kernel

private def box18909_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram10_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895869598656532a6918591a9716395a195619598538143615265328591a971935163903210a1956194609398532153859153914391a97190519031))).map Grid.toRows)
private def box18909_4_gram11_run0 : Option (Grid 12) := box18909_4_gram11_run0Rows.map Grid.ofRows
private theorem box18909_4_gram11_run0_eq : (box18909_4_gram10_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895869598656532a6918591a9716395a195619598538143615265328591a971935163903210a1956194609398532153859153914391a97190519031)) = box18909_4_gram11_run0 := by decide +kernel

private def box18909_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram11_run0.bind (run row18909Orientation.signs 1 0x86ba))).map Grid.toRows)
private def box18909_4_gram11_run32 : Option (Grid 12) := box18909_4_gram11_run32Rows.map Grid.ofRows
private theorem box18909_4_gram11_run32_eq : (box18909_4_gram11_run0.bind (run row18909Orientation.signs 1 0x86ba)) = box18909_4_gram11_run32 := by decide +kernel

private theorem box18909_4_gram11_run : box18909_4_gram10_left.bind (run row18909Orientation.signs 33 0x86baa6b8a8b6a895869598656532a6918591a9716395a195619598538143615265328591a971935163903210a1956194609398532153859153914391a97190519031) = box18909_4_gram11_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x86baa6b8a8b6a895869598656532a6918591a9716395a195619598538143615265328591a971935163903210a1956194609398532153859153914391a97190519031 box18909_4_gram11_run0_eq (box18909_4_gram11_run32_eq)

def box18909_4_gram11 : Tree 12 := .close 33 0x86baa6b8a8b6a895869598656532a6918591a9716395a195619598538143615265328591a971935163903210a1956194609398532153859153914391a97190519031
private theorem box18909_4_gram11_checked : box18909_4_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram11_run (by decide +kernel)

private def box18909_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram10_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_4_gram12_run0 : Option (Grid 12) := box18909_4_gram12_run0Rows.map Grid.ofRows
private theorem box18909_4_gram12_run0_eq : (box18909_4_gram10_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_4_gram12_run0 := by decide +kernel

private theorem box18909_4_gram12_run : box18909_4_gram10_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_4_gram12_run0 :=
  box18909_4_gram12_run0_eq

def box18909_4_gram12 : Tree 12 := .close 1 0x9531
private theorem box18909_4_gram12_checked : box18909_4_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram12_run (by decide +kernel)

def box18909_4_gram10 : Tree 12 := .split 8 0x819393516397a1757593539198319531 1 9 (40218353332800) box18909_4_gram11 box18909_4_gram12
private theorem box18909_4_gram10_checked : box18909_4_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram10_run box18909_4_gram10_left_eq box18909_4_gram10_right_eq box18909_4_gram11_checked box18909_4_gram12_checked

private def box18909_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram9_right.bind (run row18909Orientation.signs 1 0x8193))).map Grid.toRows)
private def box18909_4_gram13_run0 : Option (Grid 12) := box18909_4_gram13_run0Rows.map Grid.ofRows
private theorem box18909_4_gram13_run0_eq : (box18909_4_gram9_right.bind (run row18909Orientation.signs 1 0x8193)) = box18909_4_gram13_run0 := by decide +kernel

private theorem box18909_4_gram13_run : box18909_4_gram9_right.bind (run row18909Orientation.signs 1 0x8193) = box18909_4_gram13_run0 :=
  box18909_4_gram13_run0_eq

private def box18909_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram13_run0 0 0 5 9 (30763878047503) false).map Grid.toRows)
private def box18909_4_gram13_left : Option (Grid 12) := box18909_4_gram13_leftRows.map Grid.ofRows
private theorem box18909_4_gram13_left_eq : splitChild? row18909Orientation.signs box18909_4_gram13_run0 0 0 5 9 (30763878047503) false = box18909_4_gram13_left := by decide +kernel

private def box18909_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram13_run0 0 0 5 9 (30763878047503) true).map Grid.toRows)
private def box18909_4_gram13_right : Option (Grid 12) := box18909_4_gram13_rightRows.map Grid.ofRows
private theorem box18909_4_gram13_right_eq : splitChild? row18909Orientation.signs box18909_4_gram13_run0 0 0 5 9 (30763878047503) true = box18909_4_gram13_right := by decide +kernel

private def box18909_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram13_left.bind (run row18909Orientation.signs 32 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143b56265324361854132105496b2967695649563956195769364539253215365322130321063952153615265326390213032102153605250317591549153919051))).map Grid.toRows)
private def box18909_4_gram14_run0 : Option (Grid 12) := box18909_4_gram14_run0Rows.map Grid.ofRows
private theorem box18909_4_gram14_run0_eq : (box18909_4_gram13_left.bind (run row18909Orientation.signs 32 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143b56265324361854132105496b2967695649563956195769364539253215365322130321063952153615265326390213032102153605250317591549153919051)) = box18909_4_gram14_run0 := by decide +kernel

private def box18909_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram14_run0.bind (run row18909Orientation.signs 28 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143))).map Grid.toRows)
private def box18909_4_gram14_run32 : Option (Grid 12) := box18909_4_gram14_run32Rows.map Grid.ofRows
private theorem box18909_4_gram14_run32_eq : (box18909_4_gram14_run0.bind (run row18909Orientation.signs 28 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143)) = box18909_4_gram14_run32 := by decide +kernel

private theorem box18909_4_gram14_run : box18909_4_gram13_left.bind (run row18909Orientation.signs 60 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143b56265324361854132105496b2967695649563956195769364539253215365322130321063952153615265326390213032102153605250317591549153919051) = box18909_4_gram14_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143b56265324361854132105496b2967695649563956195769364539253215365322130321063952153615265326390213032102153605250317591549153919051 box18909_4_gram14_run0_eq (box18909_4_gram14_run32_eq)

def box18909_4_gram14 : Tree 12 := .close 60 0x2165618465838653536263528532653285916591539182312130321082b62196927686959865b26591658594618472639853865385438143b56265324361854132105496b2967695649563956195769364539253215365322130321063952153615265326390213032102153605250317591549153919051
private theorem box18909_4_gram14_checked : box18909_4_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram14_run (by decide +kernel)

private def box18909_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram13_right.bind (run row18909Orientation.signs 27 0x5496a195a971a195a971a195a971a195a971a1956453a9716395a1956532a9716395a19561526532a97185416390a175759354919051))).map Grid.toRows)
private def box18909_4_gram15_run0 : Option (Grid 12) := box18909_4_gram15_run0Rows.map Grid.ofRows
private theorem box18909_4_gram15_run0_eq : (box18909_4_gram13_right.bind (run row18909Orientation.signs 27 0x5496a195a971a195a971a195a971a195a971a1956453a9716395a1956532a9716395a19561526532a97185416390a175759354919051)) = box18909_4_gram15_run0 := by decide +kernel

private theorem box18909_4_gram15_run : box18909_4_gram13_right.bind (run row18909Orientation.signs 27 0x5496a195a971a195a971a195a971a195a971a1956453a9716395a1956532a9716395a19561526532a97185416390a175759354919051) = box18909_4_gram15_run0 :=
  box18909_4_gram15_run0_eq

private def box18909_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram15_run0 0 0 1 9 (40218353332800) false).map Grid.toRows)
private def box18909_4_gram15_left : Option (Grid 12) := box18909_4_gram15_leftRows.map Grid.ofRows
private theorem box18909_4_gram15_left_eq : splitChild? row18909Orientation.signs box18909_4_gram15_run0 0 0 1 9 (40218353332800) false = box18909_4_gram15_left := by decide +kernel

private def box18909_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram15_run0 0 0 1 9 (40218353332800) true).map Grid.toRows)
private def box18909_4_gram15_right : Option (Grid 12) := box18909_4_gram15_rightRows.map Grid.ofRows
private theorem box18909_4_gram15_right_eq : splitChild? row18909Orientation.signs box18909_4_gram15_run0 0 0 1 9 (40218353332800) true = box18909_4_gram15_right := by decide +kernel

private def box18909_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram15_left.bind (run row18909Orientation.signs 32 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b2962196927692a58695a195b2658594726398536532a891a6917691a971a2518541213032105496219692a5a19561956194985364538143859154914391a291a97192519831))).map Grid.toRows)
private def box18909_4_gram16_run0 : Option (Grid 12) := box18909_4_gram16_run0Rows.map Grid.ofRows
private theorem box18909_4_gram16_run0_eq : (box18909_4_gram15_left.bind (run row18909Orientation.signs 32 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b2962196927692a58695a195b2658594726398536532a891a6917691a971a2518541213032105496219692a5a19561956194985364538143859154914391a291a97192519831)) = box18909_4_gram16_run0 := by decide +kernel

private def box18909_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram16_run0.bind (run row18909Orientation.signs 14 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b29621969276))).map Grid.toRows)
private def box18909_4_gram16_run32 : Option (Grid 12) := box18909_4_gram16_run32Rows.map Grid.ofRows
private theorem box18909_4_gram16_run32_eq : (box18909_4_gram16_run0.bind (run row18909Orientation.signs 14 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b29621969276)) = box18909_4_gram16_run32 := by decide +kernel

private theorem box18909_4_gram16_run : box18909_4_gram15_left.bind (run row18909Orientation.signs 46 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b2962196927692a58695a195b2658594726398536532a891a6917691a971a2518541213032105496219692a5a19561956194985364538143859154914391a291a97192519831) = box18909_4_gram16_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b2962196927692a58695a195b2658594726398536532a891a6917691a971a2518541213032105496219692a5a19561956194985364538143859154914391a291a97192519831 box18909_4_gram16_run0_eq (box18909_4_gram16_run32_eq)

def box18909_4_gram16 : Tree 12 := .close 46 0x986298a1a97182312130321086ba81a9a6b8a8b682b6b2962196927692a58695a195b2658594726398536532a891a6917691a971a2518541213032105496219692a5a19561956194985364538143859154914391a291a97192519831
private theorem box18909_4_gram16_checked : box18909_4_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram16_run (by decide +kernel)

private def box18909_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram15_right.bind (run row18909Orientation.signs 5 0x65946453653254915391))).map Grid.toRows)
private def box18909_4_gram17_run0 : Option (Grid 12) := box18909_4_gram17_run0Rows.map Grid.ofRows
private theorem box18909_4_gram17_run0_eq : (box18909_4_gram15_right.bind (run row18909Orientation.signs 5 0x65946453653254915391)) = box18909_4_gram17_run0 := by decide +kernel

private theorem box18909_4_gram17_run : box18909_4_gram15_right.bind (run row18909Orientation.signs 5 0x65946453653254915391) = box18909_4_gram17_run0 :=
  box18909_4_gram17_run0_eq

def box18909_4_gram17 : Tree 12 := .close 5 0x65946453653254915391
private theorem box18909_4_gram17_checked : box18909_4_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram17_run (by decide +kernel)

def box18909_4_gram15 : Tree 12 := .split 27 0x5496a195a971a195a971a195a971a195a971a1956453a9716395a1956532a9716395a19561526532a97185416390a175759354919051 1 9 (40218353332800) box18909_4_gram16 box18909_4_gram17
private theorem box18909_4_gram15_checked : box18909_4_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram15_run box18909_4_gram15_left_eq box18909_4_gram15_right_eq box18909_4_gram16_checked box18909_4_gram17_checked

def box18909_4_gram13 : Tree 12 := .split 1 0x8193 5 9 (30763878047503) box18909_4_gram14 box18909_4_gram15
private theorem box18909_4_gram13_checked : box18909_4_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram13_run box18909_4_gram13_left_eq box18909_4_gram13_right_eq box18909_4_gram14_checked box18909_4_gram15_checked

def box18909_4_gram9 : Tree 12 := .split 3 0x619475914391 3 9 (-137046028098592) box18909_4_gram10 box18909_4_gram13
private theorem box18909_4_gram9_checked : box18909_4_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram9_run box18909_4_gram9_left_eq box18909_4_gram9_right_eq box18909_4_gram10_checked box18909_4_gram13_checked

private def box18909_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram8_right.bind (run row18909Orientation.signs 22 0x6354546364536543639265325491539143919351435163903210925391532153905354915391935190519531))).map Grid.toRows)
private def box18909_4_gram18_run0 : Option (Grid 12) := box18909_4_gram18_run0Rows.map Grid.ofRows
private theorem box18909_4_gram18_run0_eq : (box18909_4_gram8_right.bind (run row18909Orientation.signs 22 0x6354546364536543639265325491539143919351435163903210925391532153905354915391935190519531)) = box18909_4_gram18_run0 := by decide +kernel

private theorem box18909_4_gram18_run : box18909_4_gram8_right.bind (run row18909Orientation.signs 22 0x6354546364536543639265325491539143919351435163903210925391532153905354915391935190519531) = box18909_4_gram18_run0 :=
  box18909_4_gram18_run0_eq

def box18909_4_gram18 : Tree 12 := .close 22 0x6354546364536543639265325491539143919351435163903210925391532153905354915391935190519531
private theorem box18909_4_gram18_checked : box18909_4_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram18_run (by decide +kernel)

def box18909_4_gram8 : Tree 12 := .split 1 0x9153 1 9 (62531766737691) box18909_4_gram9 box18909_4_gram18
private theorem box18909_4_gram8_checked : box18909_4_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram8_run box18909_4_gram8_left_eq box18909_4_gram8_right_eq box18909_4_gram9_checked box18909_4_gram18_checked

def box18909_4_gram2 : Tree 12 := .split 2 0x63979531 5 9 (7787739462142) box18909_4_gram3 box18909_4_gram8
theorem box18909_4_gram2_checked : box18909_4_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram2_run box18909_4_gram2_left_eq box18909_4_gram2_right_eq box18909_4_gram3_checked box18909_4_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
