module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27997_3_start : Option (Grid 12) := box27997_3_startRows.map Grid.ofRows
private theorem box27997_3_start_eq : (some (angleStart row27997Pattern row27997Cuts (204896190859312, 205265626766245))) = box27997_3_start := by decide +kernel

private def box27997_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_start.bind (run row27997Orientation.signs 8 0x97642160764060927032869160918640))).map Grid.toRows)
private def box27997_3_gram0_run0 : Option (Grid 12) := box27997_3_gram0_run0Rows.map Grid.ofRows
private theorem box27997_3_gram0_run0_eq : (box27997_3_start.bind (run row27997Orientation.signs 8 0x97642160764060927032869160918640)) = box27997_3_gram0_run0 := by decide +kernel

private theorem box27997_3_gram0_run : box27997_3_start.bind (run row27997Orientation.signs 8 0x97642160764060927032869160918640) = box27997_3_gram0_run0 :=
  box27997_3_gram0_run0_eq

private def box27997_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram0_run0 0 0 3 11 (-111046945961444) false).map Grid.toRows)
private def box27997_3_gram0_left : Option (Grid 12) := box27997_3_gram0_leftRows.map Grid.ofRows
private theorem box27997_3_gram0_left_eq : splitChild? row27997Orientation.signs box27997_3_gram0_run0 0 0 3 11 (-111046945961444) false = box27997_3_gram0_left := by decide +kernel

private def box27997_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram0_run0 0 0 3 11 (-111046945961444) true).map Grid.toRows)
private def box27997_3_gram0_right : Option (Grid 12) := box27997_3_gram0_rightRows.map Grid.ofRows
private theorem box27997_3_gram0_right_eq : splitChild? row27997Orientation.signs box27997_3_gram0_run0 0 0 3 11 (-111046945961444) true = box27997_3_gram0_right := by decide +kernel

private def box27997_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram0_left.bind (run row27997Orientation.signs 6 0x87a3a3b8b493b183b083ba53))).map Grid.toRows)
private def box27997_3_gram1_run0 : Option (Grid 12) := box27997_3_gram1_run0Rows.map Grid.ofRows
private theorem box27997_3_gram1_run0_eq : (box27997_3_gram0_left.bind (run row27997Orientation.signs 6 0x87a3a3b8b493b183b083ba53)) = box27997_3_gram1_run0 := by decide +kernel

private theorem box27997_3_gram1_run : box27997_3_gram0_left.bind (run row27997Orientation.signs 6 0x87a3a3b8b493b183b083ba53) = box27997_3_gram1_run0 :=
  box27997_3_gram1_run0_eq

private def box27997_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram1_run0 0 0 1 11 (79694674503039) false).map Grid.toRows)
private def box27997_3_gram1_left : Option (Grid 12) := box27997_3_gram1_leftRows.map Grid.ofRows
private theorem box27997_3_gram1_left_eq : splitChild? row27997Orientation.signs box27997_3_gram1_run0 0 0 1 11 (79694674503039) false = box27997_3_gram1_left := by decide +kernel

private def box27997_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram1_run0 0 0 1 11 (79694674503039) true).map Grid.toRows)
private def box27997_3_gram1_right : Option (Grid 12) := box27997_3_gram1_rightRows.map Grid.ofRows
private theorem box27997_3_gram1_right_eq : splitChild? row27997Orientation.signs box27997_3_gram1_run0 0 0 1 11 (79694674503039) true = box27997_3_gram1_right := by decide +kernel

private def box27997_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram1_left.bind (run row27997Orientation.signs 23 0x976197b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384939783908398b186b1b691b091b490))).map Grid.toRows)
private def box27997_3_gram2_run0 : Option (Grid 12) := box27997_3_gram2_run0Rows.map Grid.ofRows
private theorem box27997_3_gram2_run0_eq : (box27997_3_gram1_left.bind (run row27997Orientation.signs 23 0x976197b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384939783908398b186b1b691b091b490)) = box27997_3_gram2_run0 := by decide +kernel

private theorem box27997_3_gram2_run : box27997_3_gram1_left.bind (run row27997Orientation.signs 23 0x976197b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384939783908398b186b1b691b091b490) = box27997_3_gram2_run0 :=
  box27997_3_gram2_run0_eq

def box27997_3_gram2 : Tree 12 := .close 23 0x976197b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384939783908398b186b1b691b091b490
private theorem box27997_3_gram2_checked : box27997_3_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_3_gram2_run (by decide +kernel)

private def box27997_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram1_right.bind (run row27997Orientation.signs 29 0x91b5957397509764765370326591639150913270634095b191b5b195957395b1b1959783957398b387a375a3978395b1b381a3b8b19595b1b381))).map Grid.toRows)
private def box27997_3_gram3_run0 : Option (Grid 12) := box27997_3_gram3_run0Rows.map Grid.ofRows
private theorem box27997_3_gram3_run0_eq : (box27997_3_gram1_right.bind (run row27997Orientation.signs 29 0x91b5957397509764765370326591639150913270634095b191b5b195957395b1b1959783957398b387a375a3978395b1b381a3b8b19595b1b381)) = box27997_3_gram3_run0 := by decide +kernel

private theorem box27997_3_gram3_run : box27997_3_gram1_right.bind (run row27997Orientation.signs 29 0x91b5957397509764765370326591639150913270634095b191b5b195957395b1b1959783957398b387a375a3978395b1b381a3b8b19595b1b381) = box27997_3_gram3_run0 :=
  box27997_3_gram3_run0_eq

def box27997_3_gram3 : Tree 12 := .close 29 0x91b5957397509764765370326591639150913270634095b191b5b195957395b1b1959783957398b387a375a3978395b1b381a3b8b19595b1b381
private theorem box27997_3_gram3_checked : box27997_3_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27997_3_gram3_run (by decide +kernel)

def box27997_3_gram1 : Tree 12 := .split 6 0x87a3a3b8b493b183b083ba53 1 11 (79694674503039) box27997_3_gram2 box27997_3_gram3
private theorem box27997_3_gram1_checked : box27997_3_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_3_gram1_run box27997_3_gram1_left_eq box27997_3_gram1_right_eq box27997_3_gram2_checked box27997_3_gram3_checked

private theorem box27997_3_gram4_run : box27997_3_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_3_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_3_gram0_right

private def box27997_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram0_right 0 0 1 11 (79903704787205) false).map Grid.toRows)
private def box27997_3_gram4_left : Option (Grid 12) := box27997_3_gram4_leftRows.map Grid.ofRows
private theorem box27997_3_gram4_left_eq : splitChild? row27997Orientation.signs box27997_3_gram0_right 0 0 1 11 (79903704787205) false = box27997_3_gram4_left := by decide +kernel

private def box27997_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram0_right 0 0 1 11 (79903704787205) true).map Grid.toRows)
private def box27997_3_gram4_right : Option (Grid 12) := box27997_3_gram4_rightRows.map Grid.ofRows
private theorem box27997_3_gram4_right_eq : splitChild? row27997Orientation.signs box27997_3_gram0_right 0 0 1 11 (79903704787205) true = box27997_3_gram4_right := by decide +kernel

private def box27997_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box27997_3_gram5_run0 : Option (Grid 12) := box27997_3_gram5_run0Rows.map Grid.ofRows
private theorem box27997_3_gram5_run0_eq : (box27997_3_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1)) = box27997_3_gram5_run0 := by decide +kernel

private theorem box27997_3_gram5_run : box27997_3_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1) = box27997_3_gram5_run0 :=
  box27997_3_gram5_run0_eq

def box27997_3_gram5 : Tree 12 := .close 2 0xb98398b1
private theorem box27997_3_gram5_checked : box27997_3_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27997_3_gram5_run (by decide +kernel)

private def box27997_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram4_right.bind (run row27997Orientation.signs 10 0x95b1b0915091b19595b1b19595b1b19595b1b195))).map Grid.toRows)
private def box27997_3_gram6_run0 : Option (Grid 12) := box27997_3_gram6_run0Rows.map Grid.ofRows
private theorem box27997_3_gram6_run0_eq : (box27997_3_gram4_right.bind (run row27997Orientation.signs 10 0x95b1b0915091b19595b1b19595b1b19595b1b195)) = box27997_3_gram6_run0 := by decide +kernel

private theorem box27997_3_gram6_run : box27997_3_gram4_right.bind (run row27997Orientation.signs 10 0x95b1b0915091b19595b1b19595b1b19595b1b195) = box27997_3_gram6_run0 :=
  box27997_3_gram6_run0_eq

private def box27997_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram6_run0 0 0 3 11 (-63937605559043) false).map Grid.toRows)
private def box27997_3_gram6_left : Option (Grid 12) := box27997_3_gram6_leftRows.map Grid.ofRows
private theorem box27997_3_gram6_left_eq : splitChild? row27997Orientation.signs box27997_3_gram6_run0 0 0 3 11 (-63937605559043) false = box27997_3_gram6_left := by decide +kernel

private def box27997_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram6_run0 0 0 3 11 (-63937605559043) true).map Grid.toRows)
private def box27997_3_gram6_right : Option (Grid 12) := box27997_3_gram6_rightRows.map Grid.ofRows
private theorem box27997_3_gram6_right_eq : splitChild? row27997Orientation.signs box27997_3_gram6_run0 0 0 3 11 (-63937605559043) true = box27997_3_gram6_right := by decide +kernel

private def box27997_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram6_left.bind (run row27997Orientation.signs 2 0xb493b083))).map Grid.toRows)
private def box27997_3_gram7_run0 : Option (Grid 12) := box27997_3_gram7_run0Rows.map Grid.ofRows
private theorem box27997_3_gram7_run0_eq : (box27997_3_gram6_left.bind (run row27997Orientation.signs 2 0xb493b083)) = box27997_3_gram7_run0 := by decide +kernel

private theorem box27997_3_gram7_run : box27997_3_gram6_left.bind (run row27997Orientation.signs 2 0xb493b083) = box27997_3_gram7_run0 :=
  box27997_3_gram7_run0_eq

private def box27997_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram7_run0 0 0 1 11 (108281489530801) false).map Grid.toRows)
private def box27997_3_gram7_left : Option (Grid 12) := box27997_3_gram7_leftRows.map Grid.ofRows
private theorem box27997_3_gram7_left_eq : splitChild? row27997Orientation.signs box27997_3_gram7_run0 0 0 1 11 (108281489530801) false = box27997_3_gram7_left := by decide +kernel

private def box27997_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_3_gram7_run0 0 0 1 11 (108281489530801) true).map Grid.toRows)
private def box27997_3_gram7_right : Option (Grid 12) := box27997_3_gram7_rightRows.map Grid.ofRows
private theorem box27997_3_gram7_right_eq : splitChild? row27997Orientation.signs box27997_3_gram7_run0 0 0 1 11 (108281489530801) true = box27997_3_gram7_right := by decide +kernel

private def box27997_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram7_left.bind (run row27997Orientation.signs 32 0x95b0957075a885a787a5709597648793978375637653b053706265915091854195b094b054b06590b490764063b460b49764b0537053b0915091b481b4517590b4905490943063b98493908398b195b150b1b691b091))).map Grid.toRows)
private def box27997_3_gram8_run0 : Option (Grid 12) := box27997_3_gram8_run0Rows.map Grid.ofRows
private theorem box27997_3_gram8_run0_eq : (box27997_3_gram7_left.bind (run row27997Orientation.signs 32 0x95b0957075a885a787a5709597648793978375637653b053706265915091854195b094b054b06590b490764063b460b49764b0537053b0915091b481b4517590b4905490943063b98493908398b195b150b1b691b091)) = box27997_3_gram8_run0 := by decide +kernel

private def box27997_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram8_run0.bind (run row27997Orientation.signs 11 0x95b0957075a885a787a5709597648793978375637653))).map Grid.toRows)
private def box27997_3_gram8_run32 : Option (Grid 12) := box27997_3_gram8_run32Rows.map Grid.ofRows
private theorem box27997_3_gram8_run32_eq : (box27997_3_gram8_run0.bind (run row27997Orientation.signs 11 0x95b0957075a885a787a5709597648793978375637653)) = box27997_3_gram8_run32 := by decide +kernel

private theorem box27997_3_gram8_run : box27997_3_gram7_left.bind (run row27997Orientation.signs 43 0x95b0957075a885a787a5709597648793978375637653b053706265915091854195b094b054b06590b490764063b460b49764b0537053b0915091b481b4517590b4905490943063b98493908398b195b150b1b691b091) = box27997_3_gram8_run32 :=
  run_from_eq row27997Orientation.signs 32 11 0x95b0957075a885a787a5709597648793978375637653b053706265915091854195b094b054b06590b490764063b460b49764b0537053b0915091b481b4517590b4905490943063b98493908398b195b150b1b691b091 box27997_3_gram8_run0_eq (box27997_3_gram8_run32_eq)

def box27997_3_gram8 : Tree 12 := .close 43 0x95b0957075a885a787a5709597648793978375637653b053706265915091854195b094b054b06590b490764063b460b49764b0537053b0915091b481b4517590b4905490943063b98493908398b195b150b1b691b091
private theorem box27997_3_gram8_checked : box27997_3_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27997_3_gram8_run (by decide +kernel)

private def box27997_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram7_right.bind (run row27997Orientation.signs 32 0xa186a1b56184a672764286a1ba91a691a291a9619261a651216042a7b19560b4a67295b165b1b69186916591a291b0916091a981a4819261b45198315410a9b8a1b591b5b19595b150b1ba81b051))).map Grid.toRows)
private def box27997_3_gram9_run0 : Option (Grid 12) := box27997_3_gram9_run0Rows.map Grid.ofRows
private theorem box27997_3_gram9_run0_eq : (box27997_3_gram7_right.bind (run row27997Orientation.signs 32 0xa186a1b56184a672764286a1ba91a691a291a9619261a651216042a7b19560b4a67295b165b1b69186916591a291b0916091a981a4819261b45198315410a9b8a1b591b5b19595b150b1ba81b051)) = box27997_3_gram9_run0 := by decide +kernel

private def box27997_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram9_run0.bind (run row27997Orientation.signs 7 0xa186a1b56184a672764286a1ba91))).map Grid.toRows)
private def box27997_3_gram9_run32 : Option (Grid 12) := box27997_3_gram9_run32Rows.map Grid.ofRows
private theorem box27997_3_gram9_run32_eq : (box27997_3_gram9_run0.bind (run row27997Orientation.signs 7 0xa186a1b56184a672764286a1ba91)) = box27997_3_gram9_run32 := by decide +kernel

private theorem box27997_3_gram9_run : box27997_3_gram7_right.bind (run row27997Orientation.signs 39 0xa186a1b56184a672764286a1ba91a691a291a9619261a651216042a7b19560b4a67295b165b1b69186916591a291b0916091a981a4819261b45198315410a9b8a1b591b5b19595b150b1ba81b051) = box27997_3_gram9_run32 :=
  run_from_eq row27997Orientation.signs 32 7 0xa186a1b56184a672764286a1ba91a691a291a9619261a651216042a7b19560b4a67295b165b1b69186916591a291b0916091a981a4819261b45198315410a9b8a1b591b5b19595b150b1ba81b051 box27997_3_gram9_run0_eq (box27997_3_gram9_run32_eq)

def box27997_3_gram9 : Tree 12 := .close 39 0xa186a1b56184a672764286a1ba91a691a291a9619261a651216042a7b19560b4a67295b165b1b69186916591a291b0916091a981a4819261b45198315410a9b8a1b591b5b19595b150b1ba81b051
private theorem box27997_3_gram9_checked : box27997_3_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27997_3_gram9_run (by decide +kernel)

def box27997_3_gram7 : Tree 12 := .split 2 0xb493b083 1 11 (108281489530801) box27997_3_gram8 box27997_3_gram9
private theorem box27997_3_gram7_checked : box27997_3_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27997_3_gram7_run box27997_3_gram7_left_eq box27997_3_gram7_right_eq box27997_3_gram8_checked box27997_3_gram9_checked

private def box27997_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram6_right.bind (run row27997Orientation.signs 32 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398b198a1b56184608498b380b3b053b14350b18691ba819261b451854154b0216085b9b398b1986184608498b3b4938691b041b39898b3b093b4835091b4515410))).map Grid.toRows)
private def box27997_3_gram10_run0 : Option (Grid 12) := box27997_3_gram10_run0Rows.map Grid.ofRows
private theorem box27997_3_gram10_run0_eq : (box27997_3_gram6_right.bind (run row27997Orientation.signs 32 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398b198a1b56184608498b380b3b053b14350b18691ba819261b451854154b0216085b9b398b1986184608498b3b4938691b041b39898b3b093b4835091b4515410)) = box27997_3_gram10_run0 := by decide +kernel

private def box27997_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_3_gram10_run0.bind (run row27997Orientation.signs 20 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398))).map Grid.toRows)
private def box27997_3_gram10_run32 : Option (Grid 12) := box27997_3_gram10_run32Rows.map Grid.ofRows
private theorem box27997_3_gram10_run32_eq : (box27997_3_gram10_run0.bind (run row27997Orientation.signs 20 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398)) = box27997_3_gram10_run32 := by decide +kernel

private theorem box27997_3_gram10_run : box27997_3_gram6_right.bind (run row27997Orientation.signs 52 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398b198a1b56184608498b380b3b053b14350b18691ba819261b451854154b0216085b9b398b1986184608498b3b4938691b041b39898b3b093b4835091b4515410) = box27997_3_gram10_run32 :=
  run_from_eq row27997Orientation.signs 32 20 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398b198a1b56184608498b380b3b053b14350b18691ba819261b451854154b0216085b9b398b1986184608498b3b4938691b041b39898b3b093b4835091b4515410 box27997_3_gram10_run0_eq (box27997_3_gram10_run32_eq)

def box27997_3_gram10 : Tree 12 := .close 52 0xa196a9b591b5a195ba8595b385b3b143a672a2919261b451854154b02190764085b9a9b895b8b398b198a1b56184608498b380b3b053b14350b18691ba819261b451854154b0216085b9b398b1986184608498b3b4938691b041b39898b3b093b4835091b4515410
private theorem box27997_3_gram10_checked : box27997_3_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27997_3_gram10_run (by decide +kernel)

def box27997_3_gram6 : Tree 12 := .split 10 0x95b1b0915091b19595b1b19595b1b19595b1b195 3 11 (-63937605559043) box27997_3_gram7 box27997_3_gram10
private theorem box27997_3_gram6_checked : box27997_3_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27997_3_gram6_run box27997_3_gram6_left_eq box27997_3_gram6_right_eq box27997_3_gram7_checked box27997_3_gram10_checked

def box27997_3_gram4 : Tree 12 := .split 0 0x0 1 11 (79903704787205) box27997_3_gram5 box27997_3_gram6
private theorem box27997_3_gram4_checked : box27997_3_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_3_gram4_run box27997_3_gram4_left_eq box27997_3_gram4_right_eq box27997_3_gram5_checked box27997_3_gram6_checked

def box27997_3_gram0 : Tree 12 := .split 8 0x97642160764060927032869160918640 3 11 (-111046945961444) box27997_3_gram1 box27997_3_gram4
private theorem box27997_3_gram0_checked : box27997_3_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_3_start = true :=
  Tree.checkToFrom_split_eq box27997_3_gram0_run box27997_3_gram0_left_eq box27997_3_gram0_right_eq box27997_3_gram1_checked box27997_3_gram4_checked

def box27997_3 : CoherenceTree 12 := .box box27997_3_gram0

theorem box27997_3_checked : box27997_3.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27997_3_gram0)
    box27997_3_start_eq box27997_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
