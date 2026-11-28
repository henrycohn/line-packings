module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27997_11_start : Option (Grid 12) := box27997_11_startRows.map Grid.ofRows
private theorem box27997_11_start_eq : (some (angleStart row27997Pattern row27997Cuts (207851678114774, 208221114021707))) = box27997_11_start := by decide +kernel

private def box27997_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_start.bind (run row27997Orientation.signs 10 0x63409764a9537032869163916091327086407640))).map Grid.toRows)
private def box27997_11_gram0_run0 : Option (Grid 12) := box27997_11_gram0_run0Rows.map Grid.ofRows
private theorem box27997_11_gram0_run0_eq : (box27997_11_start.bind (run row27997Orientation.signs 10 0x63409764a9537032869163916091327086407640)) = box27997_11_gram0_run0 := by decide +kernel

private theorem box27997_11_gram0_run : box27997_11_start.bind (run row27997Orientation.signs 10 0x63409764a9537032869163916091327086407640) = box27997_11_gram0_run0 :=
  box27997_11_gram0_run0_eq

private def box27997_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram0_run0 0 0 3 11 (-116858542213403) false).map Grid.toRows)
private def box27997_11_gram0_left : Option (Grid 12) := box27997_11_gram0_leftRows.map Grid.ofRows
private theorem box27997_11_gram0_left_eq : splitChild? row27997Orientation.signs box27997_11_gram0_run0 0 0 3 11 (-116858542213403) false = box27997_11_gram0_left := by decide +kernel

private def box27997_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram0_run0 0 0 3 11 (-116858542213403) true).map Grid.toRows)
private def box27997_11_gram0_right : Option (Grid 12) := box27997_11_gram0_rightRows.map Grid.ofRows
private theorem box27997_11_gram0_right_eq : splitChild? row27997Orientation.signs box27997_11_gram0_run0 0 0 3 11 (-116858542213403) true = box27997_11_gram0_right := by decide +kernel

private def box27997_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram0_left.bind (run row27997Orientation.signs 6 0xb04387a3a3b8b493b083ba53))).map Grid.toRows)
private def box27997_11_gram1_run0 : Option (Grid 12) := box27997_11_gram1_run0Rows.map Grid.ofRows
private theorem box27997_11_gram1_run0_eq : (box27997_11_gram0_left.bind (run row27997Orientation.signs 6 0xb04387a3a3b8b493b083ba53)) = box27997_11_gram1_run0 := by decide +kernel

private theorem box27997_11_gram1_run : box27997_11_gram0_left.bind (run row27997Orientation.signs 6 0xb04387a3a3b8b493b083ba53) = box27997_11_gram1_run0 :=
  box27997_11_gram1_run0_eq

private def box27997_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram1_run0 0 0 1 11 (78950793444724) false).map Grid.toRows)
private def box27997_11_gram1_left : Option (Grid 12) := box27997_11_gram1_leftRows.map Grid.ofRows
private theorem box27997_11_gram1_left_eq : splitChild? row27997Orientation.signs box27997_11_gram1_run0 0 0 1 11 (78950793444724) false = box27997_11_gram1_left := by decide +kernel

private def box27997_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram1_run0 0 0 1 11 (78950793444724) true).map Grid.toRows)
private def box27997_11_gram1_right : Option (Grid 12) := box27997_11_gram1_rightRows.map Grid.ofRows
private theorem box27997_11_gram1_right_eq : splitChild? row27997Orientation.signs box27997_11_gram1_run0 0 0 1 11 (78950793444724) true = box27997_11_gram1_right := by decide +kernel

private def box27997_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram1_left.bind (run row27997Orientation.signs 22 0xb764b691b48176b0b4909430b7a8b198b7846184b08487938493819397839183908398b186b1b691b091b490))).map Grid.toRows)
private def box27997_11_gram2_run0 : Option (Grid 12) := box27997_11_gram2_run0Rows.map Grid.ofRows
private theorem box27997_11_gram2_run0_eq : (box27997_11_gram1_left.bind (run row27997Orientation.signs 22 0xb764b691b48176b0b4909430b7a8b198b7846184b08487938493819397839183908398b186b1b691b091b490)) = box27997_11_gram2_run0 := by decide +kernel

private theorem box27997_11_gram2_run : box27997_11_gram1_left.bind (run row27997Orientation.signs 22 0xb764b691b48176b0b4909430b7a8b198b7846184b08487938493819397839183908398b186b1b691b091b490) = box27997_11_gram2_run0 :=
  box27997_11_gram2_run0_eq

def box27997_11_gram2 : Tree 12 := .close 22 0xb764b691b48176b0b4909430b7a8b198b7846184b08487938493819397839183908398b186b1b691b091b490
private theorem box27997_11_gram2_checked : box27997_11_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_11_gram2_run (by decide +kernel)

private def box27997_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram1_right.bind (run row27997Orientation.signs 3 0x71a575a3a1b5))).map Grid.toRows)
private def box27997_11_gram3_run0 : Option (Grid 12) := box27997_11_gram3_run0Rows.map Grid.ofRows
private theorem box27997_11_gram3_run0_eq : (box27997_11_gram1_right.bind (run row27997Orientation.signs 3 0x71a575a3a1b5)) = box27997_11_gram3_run0 := by decide +kernel

private theorem box27997_11_gram3_run : box27997_11_gram1_right.bind (run row27997Orientation.signs 3 0x71a575a3a1b5) = box27997_11_gram3_run0 :=
  box27997_11_gram3_run0_eq

private def box27997_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram3_run0 0 0 3 11 (-148353416875744) false).map Grid.toRows)
private def box27997_11_gram3_left : Option (Grid 12) := box27997_11_gram3_leftRows.map Grid.ofRows
private theorem box27997_11_gram3_left_eq : splitChild? row27997Orientation.signs box27997_11_gram3_run0 0 0 3 11 (-148353416875744) false = box27997_11_gram3_left := by decide +kernel

private def box27997_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram3_run0 0 0 3 11 (-148353416875744) true).map Grid.toRows)
private def box27997_11_gram3_right : Option (Grid 12) := box27997_11_gram3_rightRows.map Grid.ofRows
private theorem box27997_11_gram3_right_eq : splitChild? row27997Orientation.signs box27997_11_gram3_run0 0 0 3 11 (-148353416875744) true = box27997_11_gram3_right := by decide +kernel

private def box27997_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_11_gram4_run0 : Option (Grid 12) := box27997_11_gram4_run0Rows.map Grid.ofRows
private theorem box27997_11_gram4_run0_eq : (box27997_11_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_11_gram4_run0 := by decide +kernel

private theorem box27997_11_gram4_run : box27997_11_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_11_gram4_run0 :=
  box27997_11_gram4_run0_eq

def box27997_11_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_11_gram4_checked : box27997_11_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_11_gram4_run (by decide +kernel)

private def box27997_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram3_right.bind (run row27997Orientation.signs 21 0xb397976497b3b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083))).map Grid.toRows)
private def box27997_11_gram5_run0 : Option (Grid 12) := box27997_11_gram5_run0Rows.map Grid.ofRows
private theorem box27997_11_gram5_run0_eq : (box27997_11_gram3_right.bind (run row27997Orientation.signs 21 0xb397976497b3b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083)) = box27997_11_gram5_run0 := by decide +kernel

private theorem box27997_11_gram5_run : box27997_11_gram3_right.bind (run row27997Orientation.signs 21 0xb397976497b3b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083) = box27997_11_gram5_run0 :=
  box27997_11_gram5_run0_eq

def box27997_11_gram5 : Tree 12 := .close 21 0xb397976497b3b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083
private theorem box27997_11_gram5_checked : box27997_11_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_11_gram5_run (by decide +kernel)

def box27997_11_gram3 : Tree 12 := .split 3 0x71a575a3a1b5 3 11 (-148353416875744) box27997_11_gram4 box27997_11_gram5
private theorem box27997_11_gram3_checked : box27997_11_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_11_gram3_run box27997_11_gram3_left_eq box27997_11_gram3_right_eq box27997_11_gram4_checked box27997_11_gram5_checked

def box27997_11_gram1 : Tree 12 := .split 6 0xb04387a3a3b8b493b083ba53 1 11 (78950793444724) box27997_11_gram2 box27997_11_gram3
private theorem box27997_11_gram1_checked : box27997_11_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_11_gram1_run box27997_11_gram1_left_eq box27997_11_gram1_right_eq box27997_11_gram2_checked box27997_11_gram3_checked

private theorem box27997_11_gram6_run : box27997_11_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_11_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_11_gram0_right

private def box27997_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram0_right 0 0 1 11 (84665815166821) false).map Grid.toRows)
private def box27997_11_gram6_left : Option (Grid 12) := box27997_11_gram6_leftRows.map Grid.ofRows
private theorem box27997_11_gram6_left_eq : splitChild? row27997Orientation.signs box27997_11_gram0_right 0 0 1 11 (84665815166821) false = box27997_11_gram6_left := by decide +kernel

private def box27997_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram0_right 0 0 1 11 (84665815166821) true).map Grid.toRows)
private def box27997_11_gram6_right : Option (Grid 12) := box27997_11_gram6_rightRows.map Grid.ofRows
private theorem box27997_11_gram6_right_eq : splitChild? row27997Orientation.signs box27997_11_gram0_right 0 0 1 11 (84665815166821) true = box27997_11_gram6_right := by decide +kernel

private def box27997_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram6_left.bind (run row27997Orientation.signs 32 0x70a8a09780b470b497648793a08390837062a09197b094b07640b430a9b8b7a860b4b784976498b38793ba53b0438043b691b091b481b4909430b130b39884938193b09397839183908398b1b091))).map Grid.toRows)
private def box27997_11_gram7_run0 : Option (Grid 12) := box27997_11_gram7_run0Rows.map Grid.ofRows
private theorem box27997_11_gram7_run0_eq : (box27997_11_gram6_left.bind (run row27997Orientation.signs 32 0x70a8a09780b470b497648793a08390837062a09197b094b07640b430a9b8b7a860b4b784976498b38793ba53b0438043b691b091b481b4909430b130b39884938193b09397839183908398b1b091)) = box27997_11_gram7_run0 := by decide +kernel

private def box27997_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram7_run0.bind (run row27997Orientation.signs 7 0x70a8a09780b470b497648793a083))).map Grid.toRows)
private def box27997_11_gram7_run32 : Option (Grid 12) := box27997_11_gram7_run32Rows.map Grid.ofRows
private theorem box27997_11_gram7_run32_eq : (box27997_11_gram7_run0.bind (run row27997Orientation.signs 7 0x70a8a09780b470b497648793a083)) = box27997_11_gram7_run32 := by decide +kernel

private theorem box27997_11_gram7_run : box27997_11_gram6_left.bind (run row27997Orientation.signs 39 0x70a8a09780b470b497648793a08390837062a09197b094b07640b430a9b8b7a860b4b784976498b38793ba53b0438043b691b091b481b4909430b130b39884938193b09397839183908398b1b091) = box27997_11_gram7_run32 :=
  run_from_eq row27997Orientation.signs 32 7 0x70a8a09780b470b497648793a08390837062a09197b094b07640b430a9b8b7a860b4b784976498b38793ba53b0438043b691b091b481b4909430b130b39884938193b09397839183908398b1b091 box27997_11_gram7_run0_eq (box27997_11_gram7_run32_eq)

def box27997_11_gram7 : Tree 12 := .close 39 0x70a8a09780b470b497648793a08390837062a09197b094b07640b430a9b8b7a860b4b784976498b38793ba53b0438043b691b091b481b4909430b130b39884938193b09397839183908398b1b091
private theorem box27997_11_gram7_checked : box27997_11_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_11_gram7_run (by decide +kernel)

private def box27997_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram6_right.bind (run row27997Orientation.signs 2 0xb195b051))).map Grid.toRows)
private def box27997_11_gram8_run0 : Option (Grid 12) := box27997_11_gram8_run0Rows.map Grid.ofRows
private theorem box27997_11_gram8_run0_eq : (box27997_11_gram6_right.bind (run row27997Orientation.signs 2 0xb195b051)) = box27997_11_gram8_run0 := by decide +kernel

private theorem box27997_11_gram8_run : box27997_11_gram6_right.bind (run row27997Orientation.signs 2 0xb195b051) = box27997_11_gram8_run0 :=
  box27997_11_gram8_run0_eq

private def box27997_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram8_run0 0 0 3 11 (-71177256309251) false).map Grid.toRows)
private def box27997_11_gram8_left : Option (Grid 12) := box27997_11_gram8_leftRows.map Grid.ofRows
private theorem box27997_11_gram8_left_eq : splitChild? row27997Orientation.signs box27997_11_gram8_run0 0 0 3 11 (-71177256309251) false = box27997_11_gram8_left := by decide +kernel

private def box27997_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram8_run0 0 0 3 11 (-71177256309251) true).map Grid.toRows)
private def box27997_11_gram8_right : Option (Grid 12) := box27997_11_gram8_rightRows.map Grid.ofRows
private theorem box27997_11_gram8_right_eq : splitChild? row27997Orientation.signs box27997_11_gram8_run0 0 0 3 11 (-71177256309251) true = box27997_11_gram8_right := by decide +kernel

private theorem box27997_11_gram9_run : box27997_11_gram8_left.bind (run row27997Orientation.signs 0 0x0) = box27997_11_gram8_left :=
  run_from_zero row27997Orientation.signs 0 box27997_11_gram8_left

private def box27997_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram8_left 0 0 1 11 (110471891378642) false).map Grid.toRows)
private def box27997_11_gram9_left : Option (Grid 12) := box27997_11_gram9_leftRows.map Grid.ofRows
private theorem box27997_11_gram9_left_eq : splitChild? row27997Orientation.signs box27997_11_gram8_left 0 0 1 11 (110471891378642) false = box27997_11_gram9_left := by decide +kernel

private def box27997_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram8_left 0 0 1 11 (110471891378642) true).map Grid.toRows)
private def box27997_11_gram9_right : Option (Grid 12) := box27997_11_gram9_rightRows.map Grid.ofRows
private theorem box27997_11_gram9_right_eq : splitChild? row27997Orientation.signs box27997_11_gram8_left 0 0 1 11 (110471891378642) true = box27997_11_gram9_right := by decide +kernel

private def box27997_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram9_left.bind (run row27997Orientation.signs 10 0xa65165b16591b481b451541095b150b1b691b091))).map Grid.toRows)
private def box27997_11_gram10_run0 : Option (Grid 12) := box27997_11_gram10_run0Rows.map Grid.ofRows
private theorem box27997_11_gram10_run0_eq : (box27997_11_gram9_left.bind (run row27997Orientation.signs 10 0xa65165b16591b481b451541095b150b1b691b091)) = box27997_11_gram10_run0 := by decide +kernel

private theorem box27997_11_gram10_run : box27997_11_gram9_left.bind (run row27997Orientation.signs 10 0xa65165b16591b481b451541095b150b1b691b091) = box27997_11_gram10_run0 :=
  box27997_11_gram10_run0_eq

private def box27997_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram10_run0 0 0 3 11 (-94017899261327) false).map Grid.toRows)
private def box27997_11_gram10_left : Option (Grid 12) := box27997_11_gram10_leftRows.map Grid.ofRows
private theorem box27997_11_gram10_left_eq : splitChild? row27997Orientation.signs box27997_11_gram10_run0 0 0 3 11 (-94017899261327) false = box27997_11_gram10_left := by decide +kernel

private def box27997_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram10_run0 0 0 3 11 (-94017899261327) true).map Grid.toRows)
private def box27997_11_gram10_right : Option (Grid 12) := box27997_11_gram10_rightRows.map Grid.ofRows
private theorem box27997_11_gram10_right_eq : splitChild? row27997Orientation.signs box27997_11_gram10_run0 0 0 3 11 (-94017899261327) true = box27997_11_gram10_right := by decide +kernel

private def box27997_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram10_left.bind (run row27997Orientation.signs 18 0x8793854154b0759063409764978360915091943087a384939083a3b898b3b493b083ba53))).map Grid.toRows)
private def box27997_11_gram11_run0 : Option (Grid 12) := box27997_11_gram11_run0Rows.map Grid.ofRows
private theorem box27997_11_gram11_run0_eq : (box27997_11_gram10_left.bind (run row27997Orientation.signs 18 0x8793854154b0759063409764978360915091943087a384939083a3b898b3b493b083ba53)) = box27997_11_gram11_run0 := by decide +kernel

private theorem box27997_11_gram11_run : box27997_11_gram10_left.bind (run row27997Orientation.signs 18 0x8793854154b0759063409764978360915091943087a384939083a3b898b3b493b083ba53) = box27997_11_gram11_run0 :=
  box27997_11_gram11_run0_eq

private def box27997_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram11_run0 0 0 1 11 (97568853272731) false).map Grid.toRows)
private def box27997_11_gram11_left : Option (Grid 12) := box27997_11_gram11_leftRows.map Grid.ofRows
private theorem box27997_11_gram11_left_eq : splitChild? row27997Orientation.signs box27997_11_gram11_run0 0 0 1 11 (97568853272731) false = box27997_11_gram11_left := by decide +kernel

private def box27997_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram11_run0 0 0 1 11 (97568853272731) true).map Grid.toRows)
private def box27997_11_gram11_right : Option (Grid 12) := box27997_11_gram11_rightRows.map Grid.ofRows
private theorem box27997_11_gram11_right_eq : splitChild? row27997Orientation.signs box27997_11_gram11_run0 0 0 1 11 (97568853272731) true = box27997_11_gram11_right := by decide +kernel

private def box27997_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram11_left.bind (run row27997Orientation.signs 32 0x975075a885a787a5879375939753706295b1759075a89764879376539143854153415041759063b975a863b460b46574976494b37593765395b185b165b154b150b1b691b091b481))).map Grid.toRows)
private def box27997_11_gram12_run0 : Option (Grid 12) := box27997_11_gram12_run0Rows.map Grid.ofRows
private theorem box27997_11_gram12_run0_eq : (box27997_11_gram11_left.bind (run row27997Orientation.signs 32 0x975075a885a787a5879375939753706295b1759075a89764879376539143854153415041759063b975a863b460b46574976494b37593765395b185b165b154b150b1b691b091b481)) = box27997_11_gram12_run0 := by decide +kernel

private def box27997_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram12_run0.bind (run row27997Orientation.signs 4 0x975075a885a787a5))).map Grid.toRows)
private def box27997_11_gram12_run32 : Option (Grid 12) := box27997_11_gram12_run32Rows.map Grid.ofRows
private theorem box27997_11_gram12_run32_eq : (box27997_11_gram12_run0.bind (run row27997Orientation.signs 4 0x975075a885a787a5)) = box27997_11_gram12_run32 := by decide +kernel

private theorem box27997_11_gram12_run : box27997_11_gram11_left.bind (run row27997Orientation.signs 36 0x975075a885a787a5879375939753706295b1759075a89764879376539143854153415041759063b975a863b460b46574976494b37593765395b185b165b154b150b1b691b091b481) = box27997_11_gram12_run32 :=
  run_from_eq row27997Orientation.signs 32 4 0x975075a885a787a5879375939753706295b1759075a89764879376539143854153415041759063b975a863b460b46574976494b37593765395b185b165b154b150b1b691b091b481 box27997_11_gram12_run0_eq (box27997_11_gram12_run32_eq)

def box27997_11_gram12 : Tree 12 := .close 36 0x975075a885a787a5879375939753706295b1759075a89764879376539143854153415041759063b975a863b460b46574976494b37593765395b185b165b154b150b1b691b091b481
private theorem box27997_11_gram12_checked : box27997_11_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27997_11_gram12_run (by decide +kernel)

private def box27997_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram11_right.bind (run row27997Orientation.signs 32 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b875a863b4a674976487a38793765395b165b1b691a691659163915091a481b45185415341a9b8a4b8a3b8a1b591b59764765395b185b165b154b1b691ba81b451))).map Grid.toRows)
private def box27997_11_gram13_run0 : Option (Grid 12) := box27997_11_gram13_run0Rows.map Grid.ofRows
private theorem box27997_11_gram13_run0_eq : (box27997_11_gram11_right.bind (run row27997Orientation.signs 32 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b875a863b4a674976487a38793765395b165b1b691a691659163915091a481b45185415341a9b8a4b8a3b8a1b591b59764765395b185b165b154b1b691ba81b451)) = box27997_11_gram13_run0 := by decide +kernel

private def box27997_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram13_run0.bind (run row27997Orientation.signs 24 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b8))).map Grid.toRows)
private def box27997_11_gram13_run32 : Option (Grid 12) := box27997_11_gram13_run32Rows.map Grid.ofRows
private theorem box27997_11_gram13_run32_eq : (box27997_11_gram13_run0.bind (run row27997Orientation.signs 24 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b8)) = box27997_11_gram13_run32 := by decide +kernel

private theorem box27997_11_gram13_run : box27997_11_gram11_right.bind (run row27997Orientation.signs 56 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b875a863b4a674976487a38793765395b165b1b691a691659163915091a481b45185415341a9b8a4b8a3b8a1b591b59764765395b185b165b154b1b691ba81b451) = box27997_11_gram13_run32 :=
  run_from_eq row27997Orientation.signs 32 24 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b875a863b4a674976487a38793765395b165b1b691a691659163915091a481b45185415341a9b8a4b8a3b8a1b591b59764765395b185b165b154b1b691ba81b451 box27997_11_gram13_run0_eq (box27997_11_gram13_run32_eq)

def box27997_11_gram13 : Tree 12 := .close 56 0x917671b597a576a5a67465747154b793a691a981759075a8a1b5b7a597a597648793975376535091ba61a9617590a4b875a863b4a674976487a38793765395b165b1b691a691659163915091a481b45185415341a9b8a4b8a3b8a1b591b59764765395b185b165b154b1b691ba81b451
private theorem box27997_11_gram13_checked : box27997_11_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27997_11_gram13_run (by decide +kernel)

def box27997_11_gram11 : Tree 12 := .split 18 0x8793854154b0759063409764978360915091943087a384939083a3b898b3b493b083ba53 1 11 (97568853272731) box27997_11_gram12 box27997_11_gram13
private theorem box27997_11_gram11_checked : box27997_11_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27997_11_gram11_run box27997_11_gram11_left_eq box27997_11_gram11_right_eq box27997_11_gram12_checked box27997_11_gram13_checked

private def box27997_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram10_right.bind (run row27997Orientation.signs 9 0x854154b06184b0538691509198b3b493b043))).map Grid.toRows)
private def box27997_11_gram14_run0 : Option (Grid 12) := box27997_11_gram14_run0Rows.map Grid.ofRows
private theorem box27997_11_gram14_run0_eq : (box27997_11_gram10_right.bind (run row27997Orientation.signs 9 0x854154b06184b0538691509198b3b493b043)) = box27997_11_gram14_run0 := by decide +kernel

private theorem box27997_11_gram14_run : box27997_11_gram10_right.bind (run row27997Orientation.signs 9 0x854154b06184b0538691509198b3b493b043) = box27997_11_gram14_run0 :=
  box27997_11_gram14_run0_eq

private def box27997_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram14_run0 0 0 1 11 (97568853272731) false).map Grid.toRows)
private def box27997_11_gram14_left : Option (Grid 12) := box27997_11_gram14_leftRows.map Grid.ofRows
private theorem box27997_11_gram14_left_eq : splitChild? row27997Orientation.signs box27997_11_gram14_run0 0 0 1 11 (97568853272731) false = box27997_11_gram14_left := by decide +kernel

private def box27997_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_11_gram14_run0 0 0 1 11 (97568853272731) true).map Grid.toRows)
private def box27997_11_gram14_right : Option (Grid 12) := box27997_11_gram14_rightRows.map Grid.ofRows
private theorem box27997_11_gram14_right_eq : splitChild? row27997Orientation.signs box27997_11_gram14_run0 0 0 1 11 (97568853272731) true = box27997_11_gram14_right := by decide +kernel

private def box27997_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram14_left.bind (run row27997Orientation.signs 2 0xb091b031))).map Grid.toRows)
private def box27997_11_gram15_run0 : Option (Grid 12) := box27997_11_gram15_run0Rows.map Grid.ofRows
private theorem box27997_11_gram15_run0_eq : (box27997_11_gram14_left.bind (run row27997Orientation.signs 2 0xb091b031)) = box27997_11_gram15_run0 := by decide +kernel

private theorem box27997_11_gram15_run : box27997_11_gram14_left.bind (run row27997Orientation.signs 2 0xb091b031) = box27997_11_gram15_run0 :=
  box27997_11_gram15_run0_eq

def box27997_11_gram15 : Tree 12 := .close 2 0xb091b031
private theorem box27997_11_gram15_checked : box27997_11_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27997_11_gram15_run (by decide +kernel)

private def box27997_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram14_right.bind (run row27997Orientation.signs 32 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b6918691659150917590b43085b963b963b460b46184976485b394b37653b05395b165b150b1b691869165916391b0916091b451534191b563b485b154b1ba81b451))).map Grid.toRows)
private def box27997_11_gram16_run0 : Option (Grid 12) := box27997_11_gram16_run0Rows.map Grid.ofRows
private theorem box27997_11_gram16_run0_eq : (box27997_11_gram14_right.bind (run row27997Orientation.signs 32 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b6918691659150917590b43085b963b963b460b46184976485b394b37653b05395b165b150b1b691869165916391b0916091b451534191b563b485b154b1ba81b451)) = box27997_11_gram16_run0 := by decide +kernel

private def box27997_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram16_run0.bind (run row27997Orientation.signs 32 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b691))).map Grid.toRows)
private def box27997_11_gram16_run32 : Option (Grid 12) := box27997_11_gram16_run32Rows.map Grid.ofRows
private theorem box27997_11_gram16_run32_eq : (box27997_11_gram16_run0.bind (run row27997Orientation.signs 32 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b691)) = box27997_11_gram16_run32 := by decide +kernel

private def box27997_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram16_run32.bind (run row27997Orientation.signs 9 0x657075a885a787a576b470b460b465748764))).map Grid.toRows)
private def box27997_11_gram16_run64 : Option (Grid 12) := box27997_11_gram16_run64Rows.map Grid.ofRows
private theorem box27997_11_gram16_run64_eq : (box27997_11_gram16_run32.bind (run row27997Orientation.signs 9 0x657075a885a787a576b470b460b465748764)) = box27997_11_gram16_run64 := by decide +kernel

private theorem box27997_11_gram16_run : box27997_11_gram14_right.bind (run row27997Orientation.signs 73 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b6918691659150917590b43085b963b963b460b46184976485b394b37653b05395b165b150b1b691869165916391b0916091b451534191b563b485b154b1ba81b451) = box27997_11_gram16_run64 :=
  run_from_eq row27997Orientation.signs 32 41 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b6918691659150917590b43085b963b963b460b46184976485b394b37653b05395b165b150b1b691869165916391b0916091b451534191b563b485b154b1ba81b451 box27997_11_gram16_run0_eq (run_from_eq row27997Orientation.signs 32 9 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b691 box27997_11_gram16_run32_eq (box27997_11_gram16_run64_eq))

def box27997_11_gram16 : Tree 12 := .close 73 0x657075a885a787a576b470b460b465748764b753765370627590b43075a887a576b4876485b3b7637653b05370625341759063b975a8b7a587a563b460b4b7846574876475637653b053706265b154b1b6918691659150917590b43085b963b963b460b46184976485b394b37653b05395b165b150b1b691869165916391b0916091b451534191b563b485b154b1ba81b451
private theorem box27997_11_gram16_checked : box27997_11_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27997_11_gram16_run (by decide +kernel)

def box27997_11_gram14 : Tree 12 := .split 9 0x854154b06184b0538691509198b3b493b043 1 11 (97568853272731) box27997_11_gram15 box27997_11_gram16
private theorem box27997_11_gram14_checked : box27997_11_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27997_11_gram14_run box27997_11_gram14_left_eq box27997_11_gram14_right_eq box27997_11_gram15_checked box27997_11_gram16_checked

def box27997_11_gram10 : Tree 12 := .split 10 0xa65165b16591b481b451541095b150b1b691b091 3 11 (-94017899261327) box27997_11_gram11 box27997_11_gram14
private theorem box27997_11_gram10_checked : box27997_11_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_11_gram10_run box27997_11_gram10_left_eq box27997_11_gram10_right_eq box27997_11_gram11_checked box27997_11_gram14_checked

private def box27997_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram9_right.bind (run row27997Orientation.signs 18 0xa174a48171a997648493765365b1b6916591a981a9319431a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_11_gram17_run0 : Option (Grid 12) := box27997_11_gram17_run0Rows.map Grid.ofRows
private theorem box27997_11_gram17_run0_eq : (box27997_11_gram9_right.bind (run row27997Orientation.signs 18 0xa174a48171a997648493765365b1b6916591a981a9319431a9b8a1b591b5b19595b1ba81)) = box27997_11_gram17_run0 := by decide +kernel

private theorem box27997_11_gram17_run : box27997_11_gram9_right.bind (run row27997Orientation.signs 18 0xa174a48171a997648493765365b1b6916591a981a9319431a9b8a1b591b5b19595b1ba81) = box27997_11_gram17_run0 :=
  box27997_11_gram17_run0_eq

def box27997_11_gram17 : Tree 12 := .close 18 0xa174a48171a997648493765365b1b6916591a981a9319431a9b8a1b591b5b19595b1ba81
private theorem box27997_11_gram17_checked : box27997_11_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_11_gram17_run (by decide +kernel)

def box27997_11_gram9 : Tree 12 := .split 0 0x0 1 11 (110471891378642) box27997_11_gram10 box27997_11_gram17
private theorem box27997_11_gram9_checked : box27997_11_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_11_gram9_run box27997_11_gram9_left_eq box27997_11_gram9_right_eq box27997_11_gram10_checked box27997_11_gram17_checked

private def box27997_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_11_gram8_right.bind (run row27997Orientation.signs 17 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27997_11_gram18_run0 : Option (Grid 12) := box27997_11_gram18_run0Rows.map Grid.ofRows
private theorem box27997_11_gram18_run0_eq : (box27997_11_gram8_right.bind (run row27997Orientation.signs 17 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box27997_11_gram18_run0 := by decide +kernel

private theorem box27997_11_gram18_run : box27997_11_gram8_right.bind (run row27997Orientation.signs 17 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box27997_11_gram18_run0 :=
  box27997_11_gram18_run0_eq

def box27997_11_gram18 : Tree 12 := .close 17 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3b39898b3
private theorem box27997_11_gram18_checked : box27997_11_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_11_gram18_run (by decide +kernel)

def box27997_11_gram8 : Tree 12 := .split 2 0xb195b051 3 11 (-71177256309251) box27997_11_gram9 box27997_11_gram18
private theorem box27997_11_gram8_checked : box27997_11_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_11_gram8_run box27997_11_gram8_left_eq box27997_11_gram8_right_eq box27997_11_gram9_checked box27997_11_gram18_checked

def box27997_11_gram6 : Tree 12 := .split 0 0x0 1 11 (84665815166821) box27997_11_gram7 box27997_11_gram8
private theorem box27997_11_gram6_checked : box27997_11_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_11_gram6_run box27997_11_gram6_left_eq box27997_11_gram6_right_eq box27997_11_gram7_checked box27997_11_gram8_checked

def box27997_11_gram0 : Tree 12 := .split 10 0x63409764a9537032869163916091327086407640 3 11 (-116858542213403) box27997_11_gram1 box27997_11_gram6
private theorem box27997_11_gram0_checked : box27997_11_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_11_start = true :=
  Tree.checkToFrom_split_eq box27997_11_gram0_run box27997_11_gram0_left_eq box27997_11_gram0_right_eq box27997_11_gram1_checked box27997_11_gram6_checked

def box27997_11 : CoherenceTree 12 := .box box27997_11_gram0

theorem box27997_11_checked : box27997_11.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27997_11_gram0)
    box27997_11_start_eq box27997_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
