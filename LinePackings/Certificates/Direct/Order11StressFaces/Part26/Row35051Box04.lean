module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
private def box35051_4_start : Option (Grid 11) := box35051_4_startRows.map Grid.ofRows
private theorem box35051_4_start_eq : (some (angleStart row35051Pattern row35051Cuts (195937194194333, 196367059260328))) = box35051_4_start := by decide +kernel

private def box35051_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_start.bind (run row35051Orientation.signs 8 0x5263321021303210213032102130321021303210a398918495636153))).map Grid.toRows)
private def box35051_4_gram0_run0 : Option (Grid 11) := box35051_4_gram0_run0Rows.map Grid.ofRows
private theorem box35051_4_gram0_run0_eq : (box35051_4_start.bind (run row35051Orientation.signs 8 0x5263321021303210213032102130321021303210a398918495636153)) = box35051_4_gram0_run0 := by decide +kernel

private def box35051_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram0_run0.bind (run row35051Orientation.signs 6 0x526332102130321021303210))).map Grid.toRows)
private def box35051_4_gram0_run8 : Option (Grid 11) := box35051_4_gram0_run8Rows.map Grid.ofRows
private theorem box35051_4_gram0_run8_eq : (box35051_4_gram0_run0.bind (run row35051Orientation.signs 6 0x526332102130321021303210)) = box35051_4_gram0_run8 := by decide +kernel

private theorem box35051_4_gram0_run : box35051_4_start.bind (run row35051Orientation.signs 14 0x5263321021303210213032102130321021303210a398918495636153) = box35051_4_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x5263321021303210213032102130321021303210a398918495636153 box35051_4_gram0_run0_eq (box35051_4_gram0_run8_eq)

private def box35051_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram0_run8 0 0 5 9 (-100777516084621) false).map Grid.toRows)
private def box35051_4_gram0_left : Option (Grid 11) := box35051_4_gram0_leftRows.map Grid.ofRows
private theorem box35051_4_gram0_left_eq : splitChild? row35051Orientation.signs box35051_4_gram0_run8 0 0 5 9 (-100777516084621) false = box35051_4_gram0_left := by decide +kernel

private def box35051_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram0_run8 0 0 5 9 (-100777516084621) true).map Grid.toRows)
private def box35051_4_gram0_right : Option (Grid 11) := box35051_4_gram0_rightRows.map Grid.ofRows
private theorem box35051_4_gram0_right_eq : splitChild? row35051Orientation.signs box35051_4_gram0_run8 0 0 5 9 (-100777516084621) true = box35051_4_gram0_right := by decide +kernel

private theorem box35051_4_gram1_run : box35051_4_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_4_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_4_gram0_left

private def box35051_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram0_left 0 0 1 9 (89310701891251) false).map Grid.toRows)
private def box35051_4_gram1_left : Option (Grid 11) := box35051_4_gram1_leftRows.map Grid.ofRows
private theorem box35051_4_gram1_left_eq : splitChild? row35051Orientation.signs box35051_4_gram0_left 0 0 1 9 (89310701891251) false = box35051_4_gram1_left := by decide +kernel

private def box35051_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram0_left 0 0 1 9 (89310701891251) true).map Grid.toRows)
private def box35051_4_gram1_right : Option (Grid 11) := box35051_4_gram1_rightRows.map Grid.ofRows
private theorem box35051_4_gram1_right_eq : splitChild? row35051Orientation.signs box35051_4_gram0_left 0 0 1 9 (89310701891251) true = box35051_4_gram1_right := by decide +kernel

private def box35051_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram1_left.bind (run row35051Orientation.signs 1 0x8531))).map Grid.toRows)
private def box35051_4_gram2_run0 : Option (Grid 11) := box35051_4_gram2_run0Rows.map Grid.ofRows
private theorem box35051_4_gram2_run0_eq : (box35051_4_gram1_left.bind (run row35051Orientation.signs 1 0x8531)) = box35051_4_gram2_run0 := by decide +kernel

private theorem box35051_4_gram2_run : box35051_4_gram1_left.bind (run row35051Orientation.signs 1 0x8531) = box35051_4_gram2_run0 :=
  box35051_4_gram2_run0_eq

private def box35051_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram2_run0 0 0 5 9 (-148572287672475) false).map Grid.toRows)
private def box35051_4_gram2_left : Option (Grid 11) := box35051_4_gram2_leftRows.map Grid.ofRows
private theorem box35051_4_gram2_left_eq : splitChild? row35051Orientation.signs box35051_4_gram2_run0 0 0 5 9 (-148572287672475) false = box35051_4_gram2_left := by decide +kernel

private def box35051_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram2_run0 0 0 5 9 (-148572287672475) true).map Grid.toRows)
private def box35051_4_gram2_right : Option (Grid 11) := box35051_4_gram2_rightRows.map Grid.ofRows
private theorem box35051_4_gram2_right_eq : splitChild? row35051Orientation.signs box35051_4_gram2_run0 0 0 5 9 (-148572287672475) true = box35051_4_gram2_right := by decide +kernel

private def box35051_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram2_left.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a98350415490a398a983a398a983a398a965))).map Grid.toRows)
private def box35051_4_gram3_run0 : Option (Grid 11) := box35051_4_gram3_run0Rows.map Grid.ofRows
private theorem box35051_4_gram3_run0_eq : (box35051_4_gram2_left.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a98350415490a398a983a398a983a398a965)) = box35051_4_gram3_run0 := by decide +kernel

private def box35051_4_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram3_run0.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a983))).map Grid.toRows)
private def box35051_4_gram3_run8 : Option (Grid 11) := box35051_4_gram3_run8Rows.map Grid.ofRows
private theorem box35051_4_gram3_run8_eq : (box35051_4_gram3_run0.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a983)) = box35051_4_gram3_run8 := by decide +kernel

private def box35051_4_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram3_run8.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7))).map Grid.toRows)
private def box35051_4_gram3_run16 : Option (Grid 11) := box35051_4_gram3_run16Rows.map Grid.ofRows
private theorem box35051_4_gram3_run16_eq : (box35051_4_gram3_run8.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7)) = box35051_4_gram3_run16 := by decide +kernel

private def box35051_4_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram3_run16.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7))).map Grid.toRows)
private def box35051_4_gram3_run24 : Option (Grid 11) := box35051_4_gram3_run24Rows.map Grid.ofRows
private theorem box35051_4_gram3_run24_eq : (box35051_4_gram3_run16.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7)) = box35051_4_gram3_run24 := by decide +kernel

private def box35051_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram3_run24.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a7))).map Grid.toRows)
private def box35051_4_gram3_run32 : Option (Grid 11) := box35051_4_gram3_run32Rows.map Grid.ofRows
private theorem box35051_4_gram3_run32_eq : (box35051_4_gram3_run24.bind (run row35051Orientation.signs 8 0x312021843254524042a7a2635263a653a45354903210a3985042213082a7)) = box35051_4_gram3_run32 := by decide +kernel

private def box35051_4_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram3_run32.bind (run row35051Orientation.signs 7 0x312021843254524042a7a2635263))).map Grid.toRows)
private def box35051_4_gram3_run40 : Option (Grid 11) := box35051_4_gram3_run40Rows.map Grid.ofRows
private theorem box35051_4_gram3_run40_eq : (box35051_4_gram3_run32.bind (run row35051Orientation.signs 7 0x312021843254524042a7a2635263)) = box35051_4_gram3_run40 := by decide +kernel

private theorem box35051_4_gram3_run : box35051_4_gram2_left.bind (run row35051Orientation.signs 47 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a98350415490a398a983a398a983a398a965) = box35051_4_gram3_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a98350415490a398a983a398a983a398a965 box35051_4_gram3_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a983 box35051_4_gram3_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7 box35051_4_gram3_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7 box35051_4_gram3_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x312021843254524042a7a2635263a653a45354903210a3985042213082a7 box35051_4_gram3_run32_eq (box35051_4_gram3_run40_eq)))))

def box35051_4_gram3 : Tree 11 := .close 47 0x312021843254524042a7a2635263a653a45354903210a3985042213082a742a73254a983a45342535490a39842a7a983a263a653a45350425490a39842a7a983a263a653a45350415490a398a98350415490a398a983a398a983a398a965
private theorem box35051_4_gram3_checked : box35051_4_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram3_run (by decide +kernel)

private def box35051_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram2_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_4_gram4_run0 : Option (Grid 11) := box35051_4_gram4_run0Rows.map Grid.ofRows
private theorem box35051_4_gram4_run0_eq : (box35051_4_gram2_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_4_gram4_run0 := by decide +kernel

private theorem box35051_4_gram4_run : box35051_4_gram2_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_4_gram4_run0 :=
  box35051_4_gram4_run0_eq

private def box35051_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram4_run0 0 0 1 9 (57386464613880) false).map Grid.toRows)
private def box35051_4_gram4_left : Option (Grid 11) := box35051_4_gram4_leftRows.map Grid.ofRows
private theorem box35051_4_gram4_left_eq : splitChild? row35051Orientation.signs box35051_4_gram4_run0 0 0 1 9 (57386464613880) false = box35051_4_gram4_left := by decide +kernel

private def box35051_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram4_run0 0 0 1 9 (57386464613880) true).map Grid.toRows)
private def box35051_4_gram4_right : Option (Grid 11) := box35051_4_gram4_rightRows.map Grid.ofRows
private theorem box35051_4_gram4_right_eq : splitChild? row35051Orientation.signs box35051_4_gram4_run0 0 0 1 9 (57386464613880) true = box35051_4_gram4_right := by decide +kernel

private def box35051_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram4_left.bind (run row35051Orientation.signs 7 0x5041403191848193849154914391))).map Grid.toRows)
private def box35051_4_gram5_run0 : Option (Grid 11) := box35051_4_gram5_run0Rows.map Grid.ofRows
private theorem box35051_4_gram5_run0_eq : (box35051_4_gram4_left.bind (run row35051Orientation.signs 7 0x5041403191848193849154914391)) = box35051_4_gram5_run0 := by decide +kernel

private theorem box35051_4_gram5_run : box35051_4_gram4_left.bind (run row35051Orientation.signs 7 0x5041403191848193849154914391) = box35051_4_gram5_run0 :=
  box35051_4_gram5_run0_eq

private def box35051_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram5_run0 0 0 5 9 (-124674901878548) false).map Grid.toRows)
private def box35051_4_gram5_left : Option (Grid 11) := box35051_4_gram5_leftRows.map Grid.ofRows
private theorem box35051_4_gram5_left_eq : splitChild? row35051Orientation.signs box35051_4_gram5_run0 0 0 5 9 (-124674901878548) false = box35051_4_gram5_left := by decide +kernel

private def box35051_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram5_run0 0 0 5 9 (-124674901878548) true).map Grid.toRows)
private def box35051_4_gram5_right : Option (Grid 11) := box35051_4_gram5_rightRows.map Grid.ofRows
private theorem box35051_4_gram5_right_eq : splitChild? row35051Orientation.signs box35051_4_gram5_run0 0 0 5 9 (-124674901878548) true = box35051_4_gram5_right := by decide +kernel

private def box35051_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram5_left.bind (run row35051Orientation.signs 8 0xa386a653a386a653a386a6958695a9858593))).map Grid.toRows)
private def box35051_4_gram6_run0 : Option (Grid 11) := box35051_4_gram6_run0Rows.map Grid.ofRows
private theorem box35051_4_gram6_run0_eq : (box35051_4_gram5_left.bind (run row35051Orientation.signs 8 0xa386a653a386a653a386a6958695a9858593)) = box35051_4_gram6_run0 := by decide +kernel

private def box35051_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram6_run0.bind (run row35051Orientation.signs 1 0xa386))).map Grid.toRows)
private def box35051_4_gram6_run8 : Option (Grid 11) := box35051_4_gram6_run8Rows.map Grid.ofRows
private theorem box35051_4_gram6_run8_eq : (box35051_4_gram6_run0.bind (run row35051Orientation.signs 1 0xa386)) = box35051_4_gram6_run8 := by decide +kernel

private theorem box35051_4_gram6_run : box35051_4_gram5_left.bind (run row35051Orientation.signs 9 0xa386a653a386a653a386a6958695a9858593) = box35051_4_gram6_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa386a653a386a653a386a6958695a9858593 box35051_4_gram6_run0_eq (box35051_4_gram6_run8_eq)

private def box35051_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram6_run8 0 0 1 9 (42393940781777) false).map Grid.toRows)
private def box35051_4_gram6_left : Option (Grid 11) := box35051_4_gram6_leftRows.map Grid.ofRows
private theorem box35051_4_gram6_left_eq : splitChild? row35051Orientation.signs box35051_4_gram6_run8 0 0 1 9 (42393940781777) false = box35051_4_gram6_left := by decide +kernel

private def box35051_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram6_run8 0 0 1 9 (42393940781777) true).map Grid.toRows)
private def box35051_4_gram6_right : Option (Grid 11) := box35051_4_gram6_rightRows.map Grid.ofRows
private theorem box35051_4_gram6_right_eq : splitChild? row35051Orientation.signs box35051_4_gram6_run8 0 0 1 9 (42393940781777) true = box35051_4_gram6_right := by decide +kernel

private def box35051_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram6_left.bind (run row35051Orientation.signs 8 0x542042a7a485849354935263a253859154915391439150919041))).map Grid.toRows)
private def box35051_4_gram7_run0 : Option (Grid 11) := box35051_4_gram7_run0Rows.map Grid.ofRows
private theorem box35051_4_gram7_run0_eq : (box35051_4_gram6_left.bind (run row35051Orientation.signs 8 0x542042a7a485849354935263a253859154915391439150919041)) = box35051_4_gram7_run0 := by decide +kernel

private def box35051_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram7_run0.bind (run row35051Orientation.signs 5 0x542042a7a48584935493))).map Grid.toRows)
private def box35051_4_gram7_run8 : Option (Grid 11) := box35051_4_gram7_run8Rows.map Grid.ofRows
private theorem box35051_4_gram7_run8_eq : (box35051_4_gram7_run0.bind (run row35051Orientation.signs 5 0x542042a7a48584935493)) = box35051_4_gram7_run8 := by decide +kernel

private theorem box35051_4_gram7_run : box35051_4_gram6_left.bind (run row35051Orientation.signs 13 0x542042a7a485849354935263a253859154915391439150919041) = box35051_4_gram7_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a485849354935263a253859154915391439150919041 box35051_4_gram7_run0_eq (box35051_4_gram7_run8_eq)

def box35051_4_gram7 : Tree 11 := .close 13 0x542042a7a485849354935263a253859154915391439150919041
private theorem box35051_4_gram7_checked : box35051_4_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram7_run (by decide +kernel)

private def box35051_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram6_right.bind (run row35051Orientation.signs 8 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a2635263a653645384915491539180919031))).map Grid.toRows)
private def box35051_4_gram8_run0 : Option (Grid 11) := box35051_4_gram8_run0Rows.map Grid.ofRows
private theorem box35051_4_gram8_run0_eq : (box35051_4_gram6_right.bind (run row35051Orientation.signs 8 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a2635263a653645384915491539180919031)) = box35051_4_gram8_run0 := by decide +kernel

private def box35051_4_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram8_run0.bind (run row35051Orientation.signs 8 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a263))).map Grid.toRows)
private def box35051_4_gram8_run8 : Option (Grid 11) := box35051_4_gram8_run8Rows.map Grid.ofRows
private theorem box35051_4_gram8_run8_eq : (box35051_4_gram8_run0.bind (run row35051Orientation.signs 8 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a263)) = box35051_4_gram8_run8 := by decide +kernel

private def box35051_4_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram8_run8.bind (run row35051Orientation.signs 8 0x542042a7a496a985a263a6538591509150316420))).map Grid.toRows)
private def box35051_4_gram8_run16 : Option (Grid 11) := box35051_4_gram8_run16Rows.map Grid.ofRows
private theorem box35051_4_gram8_run16_eq : (box35051_4_gram8_run8.bind (run row35051Orientation.signs 8 0x542042a7a496a985a263a6538591509150316420)) = box35051_4_gram8_run16 := by decide +kernel

private def box35051_4_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram8_run16.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_4_gram8_run24 : Option (Grid 11) := box35051_4_gram8_run24Rows.map Grid.ofRows
private theorem box35051_4_gram8_run24_eq : (box35051_4_gram8_run16.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_4_gram8_run24 := by decide +kernel

private theorem box35051_4_gram8_run : box35051_4_gram6_right.bind (run row35051Orientation.signs 26 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a2635263a653645384915491539180919031) = box35051_4_gram8_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a2635263a653645384915491539180919031 box35051_4_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a263 box35051_4_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x542042a7a496a985a263a6538591509150316420 box35051_4_gram8_run16_eq (box35051_4_gram8_run24_eq)))

def box35051_4_gram8 : Tree 11 := .close 26 0x542042a7a496a985a263a653859150915031642042a7a486a3868695859381936083a2635263a653645384915491539180919031
private theorem box35051_4_gram8_checked : box35051_4_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram8_run (by decide +kernel)

def box35051_4_gram6 : Tree 11 := .split 9 0xa386a653a386a653a386a6958695a9858593 1 9 (42393940781777) box35051_4_gram7 box35051_4_gram8
private theorem box35051_4_gram6_checked : box35051_4_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram6_run box35051_4_gram6_left_eq box35051_4_gram6_right_eq box35051_4_gram7_checked box35051_4_gram8_checked

private def box35051_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram5_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a481a49092504250a195a98585915091))).map Grid.toRows)
private def box35051_4_gram9_run0 : Option (Grid 11) := box35051_4_gram9_run0Rows.map Grid.ofRows
private theorem box35051_4_gram9_run0_eq : (box35051_4_gram5_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a481a49092504250a195a98585915091)) = box35051_4_gram9_run0 := by decide +kernel

private def box35051_4_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram9_run0.bind (run row35051Orientation.signs 3 0x42a7a296a695))).map Grid.toRows)
private def box35051_4_gram9_run8 : Option (Grid 11) := box35051_4_gram9_run8Rows.map Grid.ofRows
private theorem box35051_4_gram9_run8_eq : (box35051_4_gram9_run0.bind (run row35051Orientation.signs 3 0x42a7a296a695)) = box35051_4_gram9_run8 := by decide +kernel

private theorem box35051_4_gram9_run : box35051_4_gram5_right.bind (run row35051Orientation.signs 11 0x42a7a296a695a481a49092504250a195a98585915091) = box35051_4_gram9_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x42a7a296a695a481a49092504250a195a98585915091 box35051_4_gram9_run0_eq (box35051_4_gram9_run8_eq)

def box35051_4_gram9 : Tree 11 := .close 11 0x42a7a296a695a481a49092504250a195a98585915091
private theorem box35051_4_gram9_checked : box35051_4_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram9_run (by decide +kernel)

def box35051_4_gram5 : Tree 11 := .split 7 0x5041403191848193849154914391 5 9 (-124674901878548) box35051_4_gram6 box35051_4_gram9
private theorem box35051_4_gram5_checked : box35051_4_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram5_run box35051_4_gram5_left_eq box35051_4_gram5_right_eq box35051_4_gram6_checked box35051_4_gram9_checked

private def box35051_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram4_right.bind (run row35051Orientation.signs 1 0x8193))).map Grid.toRows)
private def box35051_4_gram10_run0 : Option (Grid 11) := box35051_4_gram10_run0Rows.map Grid.ofRows
private theorem box35051_4_gram10_run0_eq : (box35051_4_gram4_right.bind (run row35051Orientation.signs 1 0x8193)) = box35051_4_gram10_run0 := by decide +kernel

private theorem box35051_4_gram10_run : box35051_4_gram4_right.bind (run row35051Orientation.signs 1 0x8193) = box35051_4_gram10_run0 :=
  box35051_4_gram10_run0_eq

private def box35051_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram10_run0 0 0 5 9 (-124674901878548) false).map Grid.toRows)
private def box35051_4_gram10_left : Option (Grid 11) := box35051_4_gram10_leftRows.map Grid.ofRows
private theorem box35051_4_gram10_left_eq : splitChild? row35051Orientation.signs box35051_4_gram10_run0 0 0 5 9 (-124674901878548) false = box35051_4_gram10_left := by decide +kernel

private def box35051_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram10_run0 0 0 5 9 (-124674901878548) true).map Grid.toRows)
private def box35051_4_gram10_right : Option (Grid 11) := box35051_4_gram10_rightRows.map Grid.ofRows
private theorem box35051_4_gram10_right_eq : splitChild? row35051Orientation.signs box35051_4_gram10_run0 0 0 5 9 (-124674901878548) true = box35051_4_gram10_right := by decide +kernel

private def box35051_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram10_left.bind (run row35051Orientation.signs 8 0xa263a653a386a653a386a653a386a653a386a6958695a9858593))).map Grid.toRows)
private def box35051_4_gram11_run0 : Option (Grid 11) := box35051_4_gram11_run0Rows.map Grid.ofRows
private theorem box35051_4_gram11_run0_eq : (box35051_4_gram10_left.bind (run row35051Orientation.signs 8 0xa263a653a386a653a386a653a386a653a386a6958695a9858593)) = box35051_4_gram11_run0 := by decide +kernel

private def box35051_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram11_run0.bind (run row35051Orientation.signs 5 0xa263a653a386a653a386))).map Grid.toRows)
private def box35051_4_gram11_run8 : Option (Grid 11) := box35051_4_gram11_run8Rows.map Grid.ofRows
private theorem box35051_4_gram11_run8_eq : (box35051_4_gram11_run0.bind (run row35051Orientation.signs 5 0xa263a653a386a653a386)) = box35051_4_gram11_run8 := by decide +kernel

private theorem box35051_4_gram11_run : box35051_4_gram10_left.bind (run row35051Orientation.signs 13 0xa263a653a386a653a386a653a386a653a386a6958695a9858593) = box35051_4_gram11_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0xa263a653a386a653a386a653a386a653a386a6958695a9858593 box35051_4_gram11_run0_eq (box35051_4_gram11_run8_eq)

private def box35051_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram11_run8 0 0 1 9 (73348583252565) false).map Grid.toRows)
private def box35051_4_gram11_left : Option (Grid 11) := box35051_4_gram11_leftRows.map Grid.ofRows
private theorem box35051_4_gram11_left_eq : splitChild? row35051Orientation.signs box35051_4_gram11_run8 0 0 1 9 (73348583252565) false = box35051_4_gram11_left := by decide +kernel

private def box35051_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram11_run8 0 0 1 9 (73348583252565) true).map Grid.toRows)
private def box35051_4_gram11_right : Option (Grid 11) := box35051_4_gram11_rightRows.map Grid.ofRows
private theorem box35051_4_gram11_right_eq : splitChild? row35051Orientation.signs box35051_4_gram11_run8 0 0 1 9 (73348583252565) true = box35051_4_gram11_right := by decide +kernel

private def box35051_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram11_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083a4536453425354914391809150919031))).map Grid.toRows)
private def box35051_4_gram12_run0 : Option (Grid 11) := box35051_4_gram12_run0Rows.map Grid.ofRows
private theorem box35051_4_gram12_run0_eq : (box35051_4_gram11_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083a4536453425354914391809150919031)) = box35051_4_gram12_run0 := by decide +kernel

private def box35051_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram12_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083))).map Grid.toRows)
private def box35051_4_gram12_run8 : Option (Grid 11) := box35051_4_gram12_run8Rows.map Grid.ofRows
private theorem box35051_4_gram12_run8_eq : (box35051_4_gram12_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083)) = box35051_4_gram12_run8 := by decide +kernel

private def box35051_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram12_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420))).map Grid.toRows)
private def box35051_4_gram12_run16 : Option (Grid 11) := box35051_4_gram12_run16Rows.map Grid.ofRows
private theorem box35051_4_gram12_run16_eq : (box35051_4_gram12_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420)) = box35051_4_gram12_run16 := by decide +kernel

private def box35051_4_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram12_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a453))).map Grid.toRows)
private def box35051_4_gram12_run24 : Option (Grid 11) := box35051_4_gram12_run24Rows.map Grid.ofRows
private theorem box35051_4_gram12_run24_eq : (box35051_4_gram12_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a453)) = box35051_4_gram12_run24 := by decide +kernel

private def box35051_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram12_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a7))).map Grid.toRows)
private def box35051_4_gram12_run32 : Option (Grid 11) := box35051_4_gram12_run32Rows.map Grid.ofRows
private theorem box35051_4_gram12_run32_eq : (box35051_4_gram12_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742542150214290219092808240524042a7)) = box35051_4_gram12_run32 := by decide +kernel

private def box35051_4_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram12_run32.bind (run row35051Orientation.signs 7 0xa074a054a4537092a082a4729742))).map Grid.toRows)
private def box35051_4_gram12_run40 : Option (Grid 11) := box35051_4_gram12_run40Rows.map Grid.ofRows
private theorem box35051_4_gram12_run40_eq : (box35051_4_gram12_run32.bind (run row35051Orientation.signs 7 0xa074a054a4537092a082a4729742)) = box35051_4_gram12_run40 := by decide +kernel

private theorem box35051_4_gram12_run : box35051_4_gram11_left.bind (run row35051Orientation.signs 47 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083a4536453425354914391809150919031) = box35051_4_gram12_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083a4536453425354914391809150919031 box35051_4_gram12_run0_eq (run_from_eq row35051Orientation.signs 8 31 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083 box35051_4_gram12_run8_eq (run_from_eq row35051Orientation.signs 8 23 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420 box35051_4_gram12_run16_eq (run_from_eq row35051Orientation.signs 8 15 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a453 box35051_4_gram12_run24_eq (run_from_eq row35051Orientation.signs 8 7 0xa074a054a4537092a082a4729742542150214290219092808240524042a7 box35051_4_gram12_run32_eq (box35051_4_gram12_run40_eq)))))

def box35051_4_gram12 : Tree 11 := .close 47 0xa074a054a4537092a082a4729742542150214290219092808240524042a75496a263526382616420321042a7a45386914231216061205496619460946420609480914031823042a784938193a083a4536453425354914391809150919031
private theorem box35051_4_gram12_checked : box35051_4_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram12_run (by decide +kernel)

private def box35051_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram11_right.bind (run row35051Orientation.signs 8 0x20949264425340315240642042a76094a4536453425354914391509140919031))).map Grid.toRows)
private def box35051_4_gram13_run0 : Option (Grid 11) := box35051_4_gram13_run0Rows.map Grid.ofRows
private theorem box35051_4_gram13_run0_eq : (box35051_4_gram11_right.bind (run row35051Orientation.signs 8 0x20949264425340315240642042a76094a4536453425354914391509140919031)) = box35051_4_gram13_run0 := by decide +kernel

private def box35051_4_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram13_run0.bind (run row35051Orientation.signs 8 0x20949264425340315240642042a76094))).map Grid.toRows)
private def box35051_4_gram13_run8 : Option (Grid 11) := box35051_4_gram13_run8Rows.map Grid.ofRows
private theorem box35051_4_gram13_run8_eq : (box35051_4_gram13_run0.bind (run row35051Orientation.signs 8 0x20949264425340315240642042a76094)) = box35051_4_gram13_run8 := by decide +kernel

private theorem box35051_4_gram13_run : box35051_4_gram11_right.bind (run row35051Orientation.signs 16 0x20949264425340315240642042a76094a4536453425354914391509140919031) = box35051_4_gram13_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x20949264425340315240642042a76094a4536453425354914391509140919031 box35051_4_gram13_run0_eq (box35051_4_gram13_run8_eq)

def box35051_4_gram13 : Tree 11 := .close 16 0x20949264425340315240642042a76094a4536453425354914391509140919031
private theorem box35051_4_gram13_checked : box35051_4_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram13_run (by decide +kernel)

def box35051_4_gram11 : Tree 11 := .split 13 0xa263a653a386a653a386a653a386a653a386a6958695a9858593 1 9 (73348583252565) box35051_4_gram12 box35051_4_gram13
private theorem box35051_4_gram11_checked : box35051_4_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram11_run box35051_4_gram11_left_eq box35051_4_gram11_right_eq box35051_4_gram12_checked box35051_4_gram13_checked

private def box35051_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram10_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_4_gram14_run0 : Option (Grid 11) := box35051_4_gram14_run0Rows.map Grid.ofRows
private theorem box35051_4_gram14_run0_eq : (box35051_4_gram10_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_4_gram14_run0 := by decide +kernel

private theorem box35051_4_gram14_run : box35051_4_gram10_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_4_gram14_run0 :=
  box35051_4_gram14_run0_eq

private def box35051_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram14_run0 0 0 1 9 (73348583252565) false).map Grid.toRows)
private def box35051_4_gram14_left : Option (Grid 11) := box35051_4_gram14_leftRows.map Grid.ofRows
private theorem box35051_4_gram14_left_eq : splitChild? row35051Orientation.signs box35051_4_gram14_run0 0 0 1 9 (73348583252565) false = box35051_4_gram14_left := by decide +kernel

private def box35051_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram14_run0 0 0 1 9 (73348583252565) true).map Grid.toRows)
private def box35051_4_gram14_right : Option (Grid 11) := box35051_4_gram14_rightRows.map Grid.ofRows
private theorem box35051_4_gram14_right_eq : splitChild? row35051Orientation.signs box35051_4_gram14_run0 0 0 1 9 (73348583252565) true = box35051_4_gram14_right := by decide +kernel

private def box35051_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram14_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a48554818541549092504250849381935491439150919031))).map Grid.toRows)
private def box35051_4_gram15_run0 : Option (Grid 11) := box35051_4_gram15_run0Rows.map Grid.ofRows
private theorem box35051_4_gram15_run0_eq : (box35051_4_gram14_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a48554818541549092504250849381935491439150919031)) = box35051_4_gram15_run0 := by decide +kernel

private def box35051_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram15_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a485548185415490))).map Grid.toRows)
private def box35051_4_gram15_run8 : Option (Grid 11) := box35051_4_gram15_run8Rows.map Grid.ofRows
private theorem box35051_4_gram15_run8_eq : (box35051_4_gram15_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a485548185415490)) = box35051_4_gram15_run8 := by decide +kernel

private theorem box35051_4_gram15_run : box35051_4_gram14_left.bind (run row35051Orientation.signs 16 0x42a7a296a695a985a48554818541549092504250849381935491439150919031) = box35051_4_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x42a7a296a695a985a48554818541549092504250849381935491439150919031 box35051_4_gram15_run0_eq (box35051_4_gram15_run8_eq)

def box35051_4_gram15 : Tree 11 := .close 16 0x42a7a296a695a985a48554818541549092504250849381935491439150919031
private theorem box35051_4_gram15_checked : box35051_4_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram15_run (by decide +kernel)

private def box35051_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram14_right.bind (run row35051Orientation.signs 8 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a98584938193a083859143918091509140919031))).map Grid.toRows)
private def box35051_4_gram16_run0 : Option (Grid 11) := box35051_4_gram16_run0Rows.map Grid.ofRows
private theorem box35051_4_gram16_run0_eq : (box35051_4_gram14_right.bind (run row35051Orientation.signs 8 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a98584938193a083859143918091509140919031)) = box35051_4_gram16_run0 := by decide +kernel

private def box35051_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram16_run0.bind (run row35051Orientation.signs 8 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a9858493))).map Grid.toRows)
private def box35051_4_gram16_run8 : Option (Grid 11) := box35051_4_gram16_run8Rows.map Grid.ofRows
private theorem box35051_4_gram16_run8_eq : (box35051_4_gram16_run0.bind (run row35051Orientation.signs 8 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a9858493)) = box35051_4_gram16_run8 := by decide +kernel

private def box35051_4_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram16_run8.bind (run row35051Orientation.signs 8 0x804282918261216092406140642042a786956094a2636453425354814031))).map Grid.toRows)
private def box35051_4_gram16_run16 : Option (Grid 11) := box35051_4_gram16_run16Rows.map Grid.ofRows
private theorem box35051_4_gram16_run16_eq : (box35051_4_gram16_run8.bind (run row35051Orientation.signs 8 0x804282918261216092406140642042a786956094a2636453425354814031)) = box35051_4_gram16_run16 := by decide +kernel

private def box35051_4_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram16_run16.bind (run row35051Orientation.signs 7 0x8042829182612160924061406420))).map Grid.toRows)
private def box35051_4_gram16_run24 : Option (Grid 11) := box35051_4_gram16_run24Rows.map Grid.ofRows
private theorem box35051_4_gram16_run24_eq : (box35051_4_gram16_run16.bind (run row35051Orientation.signs 7 0x8042829182612160924061406420)) = box35051_4_gram16_run24 := by decide +kernel

private theorem box35051_4_gram16_run : box35051_4_gram14_right.bind (run row35051Orientation.signs 31 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a98584938193a083859143918091509140919031) = box35051_4_gram16_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a98584938193a083859143918091509140919031 box35051_4_gram16_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a9858493 box35051_4_gram16_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x804282918261216092406140642042a786956094a2636453425354814031 box35051_4_gram16_run16_eq (box35051_4_gram16_run24_eq)))

def box35051_4_gram16 : Tree 11 := .close 31 0x804282918261216092406140642042a786956094a26364534253548140315490a4808230a398a695a095a98584938193a083859143918091509140919031
private theorem box35051_4_gram16_checked : box35051_4_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram16_run (by decide +kernel)

def box35051_4_gram14 : Tree 11 := .split 1 0x8593 1 9 (73348583252565) box35051_4_gram15 box35051_4_gram16
private theorem box35051_4_gram14_checked : box35051_4_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram14_run box35051_4_gram14_left_eq box35051_4_gram14_right_eq box35051_4_gram15_checked box35051_4_gram16_checked

def box35051_4_gram10 : Tree 11 := .split 1 0x8193 5 9 (-124674901878548) box35051_4_gram11 box35051_4_gram14
private theorem box35051_4_gram10_checked : box35051_4_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram10_run box35051_4_gram10_left_eq box35051_4_gram10_right_eq box35051_4_gram11_checked box35051_4_gram14_checked

def box35051_4_gram4 : Tree 11 := .split 1 0x8593 1 9 (57386464613880) box35051_4_gram5 box35051_4_gram10
private theorem box35051_4_gram4_checked : box35051_4_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram4_run box35051_4_gram4_left_eq box35051_4_gram4_right_eq box35051_4_gram5_checked box35051_4_gram10_checked

def box35051_4_gram2 : Tree 11 := .split 1 0x8531 5 9 (-148572287672475) box35051_4_gram3 box35051_4_gram4
private theorem box35051_4_gram2_checked : box35051_4_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram2_run box35051_4_gram2_left_eq box35051_4_gram2_right_eq box35051_4_gram3_checked box35051_4_gram4_checked

private theorem box35051_4_gram17_run : box35051_4_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_4_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_4_gram1_right

private def box35051_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram1_right 0 0 5 9 (-136211852524138) false).map Grid.toRows)
private def box35051_4_gram17_left : Option (Grid 11) := box35051_4_gram17_leftRows.map Grid.ofRows
private theorem box35051_4_gram17_left_eq : splitChild? row35051Orientation.signs box35051_4_gram1_right 0 0 5 9 (-136211852524138) false = box35051_4_gram17_left := by decide +kernel

private def box35051_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram1_right 0 0 5 9 (-136211852524138) true).map Grid.toRows)
private def box35051_4_gram17_right : Option (Grid 11) := box35051_4_gram17_rightRows.map Grid.ofRows
private theorem box35051_4_gram17_right_eq : splitChild? row35051Orientation.signs box35051_4_gram1_right 0 0 5 9 (-136211852524138) true = box35051_4_gram17_right := by decide +kernel

private def box35051_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram17_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_4_gram18_run0 : Option (Grid 11) := box35051_4_gram18_run0Rows.map Grid.ofRows
private theorem box35051_4_gram18_run0_eq : (box35051_4_gram17_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_4_gram18_run0 := by decide +kernel

private theorem box35051_4_gram18_run : box35051_4_gram17_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_4_gram18_run0 :=
  box35051_4_gram18_run0_eq

def box35051_4_gram18 : Tree 11 := .close 1 0x9051
private theorem box35051_4_gram18_checked : box35051_4_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram18_run (by decide +kernel)

private def box35051_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram17_right.bind (run row35051Orientation.signs 5 0xa69586956195a9858593))).map Grid.toRows)
private def box35051_4_gram19_run0 : Option (Grid 11) := box35051_4_gram19_run0Rows.map Grid.ofRows
private theorem box35051_4_gram19_run0_eq : (box35051_4_gram17_right.bind (run row35051Orientation.signs 5 0xa69586956195a9858593)) = box35051_4_gram19_run0 := by decide +kernel

private theorem box35051_4_gram19_run : box35051_4_gram17_right.bind (run row35051Orientation.signs 5 0xa69586956195a9858593) = box35051_4_gram19_run0 :=
  box35051_4_gram19_run0_eq

private def box35051_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram19_run0 0 0 1 9 (121234939168622) false).map Grid.toRows)
private def box35051_4_gram19_left : Option (Grid 11) := box35051_4_gram19_leftRows.map Grid.ofRows
private theorem box35051_4_gram19_left_eq : splitChild? row35051Orientation.signs box35051_4_gram19_run0 0 0 1 9 (121234939168622) false = box35051_4_gram19_left := by decide +kernel

private def box35051_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram19_run0 0 0 1 9 (121234939168622) true).map Grid.toRows)
private def box35051_4_gram19_right : Option (Grid 11) := box35051_4_gram19_rightRows.map Grid.ofRows
private theorem box35051_4_gram19_right_eq : splitChild? row35051Orientation.signs box35051_4_gram19_run0 0 0 1 9 (121234939168622) true = box35051_4_gram19_right := by decide +kernel

private def box35051_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram19_left.bind (run row35051Orientation.signs 8 0xa05154314031a18681935491439150919031))).map Grid.toRows)
private def box35051_4_gram20_run0 : Option (Grid 11) := box35051_4_gram20_run0Rows.map Grid.ofRows
private theorem box35051_4_gram20_run0_eq : (box35051_4_gram19_left.bind (run row35051Orientation.signs 8 0xa05154314031a18681935491439150919031)) = box35051_4_gram20_run0 := by decide +kernel

private def box35051_4_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram20_run0.bind (run row35051Orientation.signs 1 0xa051))).map Grid.toRows)
private def box35051_4_gram20_run8 : Option (Grid 11) := box35051_4_gram20_run8Rows.map Grid.ofRows
private theorem box35051_4_gram20_run8_eq : (box35051_4_gram20_run0.bind (run row35051Orientation.signs 1 0xa051)) = box35051_4_gram20_run8 := by decide +kernel

private theorem box35051_4_gram20_run : box35051_4_gram19_left.bind (run row35051Orientation.signs 9 0xa05154314031a18681935491439150919031) = box35051_4_gram20_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa05154314031a18681935491439150919031 box35051_4_gram20_run0_eq (box35051_4_gram20_run8_eq)

private def box35051_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram20_run8 0 0 5 9 (-118494684304380) false).map Grid.toRows)
private def box35051_4_gram20_left : Option (Grid 11) := box35051_4_gram20_leftRows.map Grid.ofRows
private theorem box35051_4_gram20_left_eq : splitChild? row35051Orientation.signs box35051_4_gram20_run8 0 0 5 9 (-118494684304380) false = box35051_4_gram20_left := by decide +kernel

private def box35051_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram20_run8 0 0 5 9 (-118494684304380) true).map Grid.toRows)
private def box35051_4_gram20_right : Option (Grid 11) := box35051_4_gram20_rightRows.map Grid.ofRows
private theorem box35051_4_gram20_right_eq : splitChild? row35051Orientation.signs box35051_4_gram20_run8 0 0 5 9 (-118494684304380) true = box35051_4_gram20_right := by decide +kernel

private def box35051_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram20_left.bind (run row35051Orientation.signs 8 0x9251529092405240214042a7a263a653a453a386a69586958593425354915091))).map Grid.toRows)
private def box35051_4_gram21_run0 : Option (Grid 11) := box35051_4_gram21_run0Rows.map Grid.ofRows
private theorem box35051_4_gram21_run0_eq : (box35051_4_gram20_left.bind (run row35051Orientation.signs 8 0x9251529092405240214042a7a263a653a453a386a69586958593425354915091)) = box35051_4_gram21_run0 := by decide +kernel

private def box35051_4_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram21_run0.bind (run row35051Orientation.signs 8 0x9251529092405240214042a7a263a653))).map Grid.toRows)
private def box35051_4_gram21_run8 : Option (Grid 11) := box35051_4_gram21_run8Rows.map Grid.ofRows
private theorem box35051_4_gram21_run8_eq : (box35051_4_gram21_run0.bind (run row35051Orientation.signs 8 0x9251529092405240214042a7a263a653)) = box35051_4_gram21_run8 := by decide +kernel

private theorem box35051_4_gram21_run : box35051_4_gram20_left.bind (run row35051Orientation.signs 16 0x9251529092405240214042a7a263a653a453a386a69586958593425354915091) = box35051_4_gram21_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x9251529092405240214042a7a263a653a453a386a69586958593425354915091 box35051_4_gram21_run0_eq (box35051_4_gram21_run8_eq)

def box35051_4_gram21 : Tree 11 := .close 16 0x9251529092405240214042a7a263a653a453a386a69586958593425354915091
private theorem box35051_4_gram21_checked : box35051_4_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram21_run (by decide +kernel)

private def box35051_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram20_right.bind (run row35051Orientation.signs 8 0x54325240324042a7a263a490a386a6958695a095a9858593))).map Grid.toRows)
private def box35051_4_gram22_run0 : Option (Grid 11) := box35051_4_gram22_run0Rows.map Grid.ofRows
private theorem box35051_4_gram22_run0_eq : (box35051_4_gram20_right.bind (run row35051Orientation.signs 8 0x54325240324042a7a263a490a386a6958695a095a9858593)) = box35051_4_gram22_run0 := by decide +kernel

private def box35051_4_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram22_run0.bind (run row35051Orientation.signs 4 0x54325240324042a7))).map Grid.toRows)
private def box35051_4_gram22_run8 : Option (Grid 11) := box35051_4_gram22_run8Rows.map Grid.ofRows
private theorem box35051_4_gram22_run8_eq : (box35051_4_gram22_run0.bind (run row35051Orientation.signs 4 0x54325240324042a7)) = box35051_4_gram22_run8 := by decide +kernel

private theorem box35051_4_gram22_run : box35051_4_gram20_right.bind (run row35051Orientation.signs 12 0x54325240324042a7a263a490a386a6958695a095a9858593) = box35051_4_gram22_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x54325240324042a7a263a490a386a6958695a095a9858593 box35051_4_gram22_run0_eq (box35051_4_gram22_run8_eq)

def box35051_4_gram22 : Tree 11 := .close 12 0x54325240324042a7a263a490a386a6958695a095a9858593
private theorem box35051_4_gram22_checked : box35051_4_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram22_run (by decide +kernel)

def box35051_4_gram20 : Tree 11 := .split 9 0xa05154314031a18681935491439150919031 5 9 (-118494684304380) box35051_4_gram21 box35051_4_gram22
private theorem box35051_4_gram20_checked : box35051_4_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram20_run box35051_4_gram20_left_eq box35051_4_gram20_right_eq box35051_4_gram21_checked box35051_4_gram22_checked

private def box35051_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram19_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_4_gram23_run0 : Option (Grid 11) := box35051_4_gram23_run0Rows.map Grid.ofRows
private theorem box35051_4_gram23_run0_eq : (box35051_4_gram19_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_4_gram23_run0 := by decide +kernel

private theorem box35051_4_gram23_run : box35051_4_gram19_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_4_gram23_run0 :=
  box35051_4_gram23_run0_eq

def box35051_4_gram23 : Tree 11 := .close 1 0x9051
private theorem box35051_4_gram23_checked : box35051_4_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram23_run (by decide +kernel)

def box35051_4_gram19 : Tree 11 := .split 5 0xa69586956195a9858593 1 9 (121234939168622) box35051_4_gram20 box35051_4_gram23
private theorem box35051_4_gram19_checked : box35051_4_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram19_run box35051_4_gram19_left_eq box35051_4_gram19_right_eq box35051_4_gram20_checked box35051_4_gram23_checked

def box35051_4_gram17 : Tree 11 := .split 0 0x0 5 9 (-136211852524138) box35051_4_gram18 box35051_4_gram19
private theorem box35051_4_gram17_checked : box35051_4_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram17_run box35051_4_gram17_left_eq box35051_4_gram17_right_eq box35051_4_gram18_checked box35051_4_gram19_checked

def box35051_4_gram1 : Tree 11 := .split 0 0x0 1 9 (89310701891251) box35051_4_gram2 box35051_4_gram17
private theorem box35051_4_gram1_checked : box35051_4_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram1_run box35051_4_gram1_left_eq box35051_4_gram1_right_eq box35051_4_gram2_checked box35051_4_gram17_checked

private theorem box35051_4_gram24_run : box35051_4_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_4_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_4_gram0_right

private def box35051_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram0_right 0 0 1 9 (110914643298418) false).map Grid.toRows)
private def box35051_4_gram24_left : Option (Grid 11) := box35051_4_gram24_leftRows.map Grid.ofRows
private theorem box35051_4_gram24_left_eq : splitChild? row35051Orientation.signs box35051_4_gram0_right 0 0 1 9 (110914643298418) false = box35051_4_gram24_left := by decide +kernel

private def box35051_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram0_right 0 0 1 9 (110914643298418) true).map Grid.toRows)
private def box35051_4_gram24_right : Option (Grid 11) := box35051_4_gram24_rightRows.map Grid.ofRows
private theorem box35051_4_gram24_right_eq : splitChild? row35051Orientation.signs box35051_4_gram0_right 0 0 1 9 (110914643298418) true = box35051_4_gram24_right := by decide +kernel

private theorem box35051_4_gram25_run : box35051_4_gram24_left.bind (run row35051Orientation.signs 0 0x0) = box35051_4_gram24_left :=
  run_from_zero row35051Orientation.signs 0 box35051_4_gram24_left

private def box35051_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram24_left 0 0 5 9 (-52982744496767) false).map Grid.toRows)
private def box35051_4_gram25_left : Option (Grid 11) := box35051_4_gram25_leftRows.map Grid.ofRows
private theorem box35051_4_gram25_left_eq : splitChild? row35051Orientation.signs box35051_4_gram24_left 0 0 5 9 (-52982744496767) false = box35051_4_gram25_left := by decide +kernel

private def box35051_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram24_left 0 0 5 9 (-52982744496767) true).map Grid.toRows)
private def box35051_4_gram25_right : Option (Grid 11) := box35051_4_gram25_rightRows.map Grid.ofRows
private theorem box35051_4_gram25_right_eq : splitChild? row35051Orientation.signs box35051_4_gram24_left 0 0 5 9 (-52982744496767) true = box35051_4_gram25_right := by decide +kernel

private def box35051_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram25_left.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_4_gram26_run0 : Option (Grid 11) := box35051_4_gram26_run0Rows.map Grid.ofRows
private theorem box35051_4_gram26_run0_eq : (box35051_4_gram25_left.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_4_gram26_run0 := by decide +kernel

private theorem box35051_4_gram26_run : box35051_4_gram25_left.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_4_gram26_run0 :=
  box35051_4_gram26_run0_eq

private def box35051_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram26_run0 0 0 1 9 (68188435317463) false).map Grid.toRows)
private def box35051_4_gram26_left : Option (Grid 11) := box35051_4_gram26_leftRows.map Grid.ofRows
private theorem box35051_4_gram26_left_eq : splitChild? row35051Orientation.signs box35051_4_gram26_run0 0 0 1 9 (68188435317463) false = box35051_4_gram26_left := by decide +kernel

private def box35051_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram26_run0 0 0 1 9 (68188435317463) true).map Grid.toRows)
private def box35051_4_gram26_right : Option (Grid 11) := box35051_4_gram26_rightRows.map Grid.ofRows
private theorem box35051_4_gram26_right_eq : splitChild? row35051Orientation.signs box35051_4_gram26_run0 0 0 1 9 (68188435317463) true = box35051_4_gram26_right := by decide +kernel

private def box35051_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram26_left.bind (run row35051Orientation.signs 8 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250a398a0958193a0834391809150919031))).map Grid.toRows)
private def box35051_4_gram27_run0 : Option (Grid 11) := box35051_4_gram27_run0Rows.map Grid.ofRows
private theorem box35051_4_gram27_run0_eq : (box35051_4_gram26_left.bind (run row35051Orientation.signs 8 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250a398a0958193a0834391809150919031)) = box35051_4_gram27_run0 := by decide +kernel

private def box35051_4_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram27_run0.bind (run row35051Orientation.signs 8 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250))).map Grid.toRows)
private def box35051_4_gram27_run8 : Option (Grid 11) := box35051_4_gram27_run8Rows.map Grid.ofRows
private theorem box35051_4_gram27_run8_eq : (box35051_4_gram27_run0.bind (run row35051Orientation.signs 8 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250)) = box35051_4_gram27_run8 := by decide +kernel

private def box35051_4_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram27_run8.bind (run row35051Orientation.signs 8 0xa274a253a472a48142503250a39842a7a195a263))).map Grid.toRows)
private def box35051_4_gram27_run16 : Option (Grid 11) := box35051_4_gram27_run16Rows.map Grid.ofRows
private theorem box35051_4_gram27_run16_eq : (box35051_4_gram27_run8.bind (run row35051Orientation.signs 8 0xa274a253a472a48142503250a39842a7a195a263)) = box35051_4_gram27_run16 := by decide +kernel

private def box35051_4_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram27_run16.bind (run row35051Orientation.signs 2 0xa274a253))).map Grid.toRows)
private def box35051_4_gram27_run24 : Option (Grid 11) := box35051_4_gram27_run24Rows.map Grid.ofRows
private theorem box35051_4_gram27_run24_eq : (box35051_4_gram27_run16.bind (run row35051Orientation.signs 2 0xa274a253)) = box35051_4_gram27_run24 := by decide +kernel

private theorem box35051_4_gram27_run : box35051_4_gram26_left.bind (run row35051Orientation.signs 26 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250a398a0958193a0834391809150919031) = box35051_4_gram27_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250a398a0958193a0834391809150919031 box35051_4_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 10 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250 box35051_4_gram27_run8_eq (run_from_eq row35051Orientation.signs 8 2 0xa274a253a472a48142503250a39842a7a195a263 box35051_4_gram27_run16_eq (box35051_4_gram27_run24_eq)))

def box35051_4_gram27 : Tree 11 := .close 26 0xa274a253a472a48142503250a39842a7a195a2635263a653a981534140315490a1903250a398a0958193a0834391809150919031
private theorem box35051_4_gram27_checked : box35051_4_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram27_run (by decide +kernel)

private def box35051_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram26_right.bind (run row35051Orientation.signs 6 0x80914031a395819343919031))).map Grid.toRows)
private def box35051_4_gram28_run0 : Option (Grid 11) := box35051_4_gram28_run0Rows.map Grid.ofRows
private theorem box35051_4_gram28_run0_eq : (box35051_4_gram26_right.bind (run row35051Orientation.signs 6 0x80914031a395819343919031)) = box35051_4_gram28_run0 := by decide +kernel

private theorem box35051_4_gram28_run : box35051_4_gram26_right.bind (run row35051Orientation.signs 6 0x80914031a395819343919031) = box35051_4_gram28_run0 :=
  box35051_4_gram28_run0_eq

private def box35051_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram28_run0 0 0 5 9 (-76880130290694) false).map Grid.toRows)
private def box35051_4_gram28_left : Option (Grid 11) := box35051_4_gram28_leftRows.map Grid.ofRows
private theorem box35051_4_gram28_left_eq : splitChild? row35051Orientation.signs box35051_4_gram28_run0 0 0 5 9 (-76880130290694) false = box35051_4_gram28_left := by decide +kernel

private def box35051_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram28_run0 0 0 5 9 (-76880130290694) true).map Grid.toRows)
private def box35051_4_gram28_right : Option (Grid 11) := box35051_4_gram28_rightRows.map Grid.ofRows
private theorem box35051_4_gram28_right_eq : splitChild? row35051Orientation.signs box35051_4_gram28_run0 0 0 5 9 (-76880130290694) true = box35051_4_gram28_right := by decide +kernel

private def box35051_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram28_left.bind (run row35051Orientation.signs 7 0xa490a398a095a9858593a0835091))).map Grid.toRows)
private def box35051_4_gram29_run0 : Option (Grid 11) := box35051_4_gram29_run0Rows.map Grid.ofRows
private theorem box35051_4_gram29_run0_eq : (box35051_4_gram28_left.bind (run row35051Orientation.signs 7 0xa490a398a095a9858593a0835091)) = box35051_4_gram29_run0 := by decide +kernel

private theorem box35051_4_gram29_run : box35051_4_gram28_left.bind (run row35051Orientation.signs 7 0xa490a398a095a9858593a0835091) = box35051_4_gram29_run0 :=
  box35051_4_gram29_run0_eq

private def box35051_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram29_run0 0 0 1 9 (89551539307940) false).map Grid.toRows)
private def box35051_4_gram29_left : Option (Grid 11) := box35051_4_gram29_leftRows.map Grid.ofRows
private theorem box35051_4_gram29_left_eq : splitChild? row35051Orientation.signs box35051_4_gram29_run0 0 0 1 9 (89551539307940) false = box35051_4_gram29_left := by decide +kernel

private def box35051_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram29_run0 0 0 1 9 (89551539307940) true).map Grid.toRows)
private def box35051_4_gram29_right : Option (Grid 11) := box35051_4_gram29_rightRows.map Grid.ofRows
private theorem box35051_4_gram29_right_eq : splitChild? row35051Orientation.signs box35051_4_gram29_run0 0 0 1 9 (89551539307940) true = box35051_4_gram29_right := by decide +kernel

private def box35051_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram29_left.bind (run row35051Orientation.signs 8 0xa274a263a653a453a4725341549042503250a39842a7a9858593a2635263a65354915391439150919031))).map Grid.toRows)
private def box35051_4_gram30_run0 : Option (Grid 11) := box35051_4_gram30_run0Rows.map Grid.ofRows
private theorem box35051_4_gram30_run0_eq : (box35051_4_gram29_left.bind (run row35051Orientation.signs 8 0xa274a263a653a453a4725341549042503250a39842a7a9858593a2635263a65354915391439150919031)) = box35051_4_gram30_run0 := by decide +kernel

private def box35051_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram30_run0.bind (run row35051Orientation.signs 8 0xa274a263a653a453a4725341549042503250a39842a7a9858593))).map Grid.toRows)
private def box35051_4_gram30_run8 : Option (Grid 11) := box35051_4_gram30_run8Rows.map Grid.ofRows
private theorem box35051_4_gram30_run8_eq : (box35051_4_gram30_run0.bind (run row35051Orientation.signs 8 0xa274a263a653a453a4725341549042503250a39842a7a9858593)) = box35051_4_gram30_run8 := by decide +kernel

private def box35051_4_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram30_run8.bind (run row35051Orientation.signs 5 0xa274a263a653a453a472))).map Grid.toRows)
private def box35051_4_gram30_run16 : Option (Grid 11) := box35051_4_gram30_run16Rows.map Grid.ofRows
private theorem box35051_4_gram30_run16_eq : (box35051_4_gram30_run8.bind (run row35051Orientation.signs 5 0xa274a263a653a453a472)) = box35051_4_gram30_run16 := by decide +kernel

private theorem box35051_4_gram30_run : box35051_4_gram29_left.bind (run row35051Orientation.signs 21 0xa274a263a653a453a4725341549042503250a39842a7a9858593a2635263a65354915391439150919031) = box35051_4_gram30_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0xa274a263a653a453a4725341549042503250a39842a7a9858593a2635263a65354915391439150919031 box35051_4_gram30_run0_eq (run_from_eq row35051Orientation.signs 8 5 0xa274a263a653a453a4725341549042503250a39842a7a9858593 box35051_4_gram30_run8_eq (box35051_4_gram30_run16_eq))

def box35051_4_gram30 : Tree 11 := .close 21 0xa274a263a653a453a4725341549042503250a39842a7a9858593a2635263a65354915391439150919031
private theorem box35051_4_gram30_checked : box35051_4_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram30_run (by decide +kernel)

private def box35051_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram29_right.bind (run row35051Orientation.signs 8 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a4809250a095849381934391809150919031))).map Grid.toRows)
private def box35051_4_gram31_run0 : Option (Grid 11) := box35051_4_gram31_run0Rows.map Grid.ofRows
private theorem box35051_4_gram31_run0_eq : (box35051_4_gram29_right.bind (run row35051Orientation.signs 8 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a4809250a095849381934391809150919031)) = box35051_4_gram31_run0 := by decide +kernel

private def box35051_4_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram31_run0.bind (run row35051Orientation.signs 8 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a480))).map Grid.toRows)
private def box35051_4_gram31_run8 : Option (Grid 11) := box35051_4_gram31_run8Rows.map Grid.ofRows
private theorem box35051_4_gram31_run8_eq : (box35051_4_gram31_run0.bind (run row35051Orientation.signs 8 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a480)) = box35051_4_gram31_run8 := by decide +kernel

private def box35051_4_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram31_run8.bind (run row35051Orientation.signs 8 0x5432548154613240614064206198609842a7a296))).map Grid.toRows)
private def box35051_4_gram31_run16 : Option (Grid 11) := box35051_4_gram31_run16Rows.map Grid.ofRows
private theorem box35051_4_gram31_run16_eq : (box35051_4_gram31_run8.bind (run row35051Orientation.signs 8 0x5432548154613240614064206198609842a7a296)) = box35051_4_gram31_run16 := by decide +kernel

private def box35051_4_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram31_run16.bind (run row35051Orientation.signs 2 0x54325481))).map Grid.toRows)
private def box35051_4_gram31_run24 : Option (Grid 11) := box35051_4_gram31_run24Rows.map Grid.ofRows
private theorem box35051_4_gram31_run24_eq : (box35051_4_gram31_run16.bind (run row35051Orientation.signs 2 0x54325481)) = box35051_4_gram31_run24 := by decide +kernel

private theorem box35051_4_gram31_run : box35051_4_gram29_right.bind (run row35051Orientation.signs 26 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a4809250a095849381934391809150919031) = box35051_4_gram31_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a4809250a095849381934391809150919031 box35051_4_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a480 box35051_4_gram31_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x5432548154613240614064206198609842a7a296 box35051_4_gram31_run16_eq (box35051_4_gram31_run24_eq)))

def box35051_4_gram31 : Tree 11 := .close 26 0x5432548154613240614064206198609842a7a296a6958695a9854253854140315490a4809250a095849381934391809150919031
private theorem box35051_4_gram31_checked : box35051_4_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram31_run (by decide +kernel)

def box35051_4_gram29 : Tree 11 := .split 7 0xa490a398a095a9858593a0835091 1 9 (89551539307940) box35051_4_gram30 box35051_4_gram31
private theorem box35051_4_gram29_checked : box35051_4_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram29_run box35051_4_gram29_left_eq box35051_4_gram29_right_eq box35051_4_gram30_checked box35051_4_gram31_checked

private def box35051_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram28_right.bind (run row35051Orientation.signs 8 0x542042a7a493a2635263a953a653534154903250a398a395a98585935091))).map Grid.toRows)
private def box35051_4_gram32_run0 : Option (Grid 11) := box35051_4_gram32_run0Rows.map Grid.ofRows
private theorem box35051_4_gram32_run0_eq : (box35051_4_gram28_right.bind (run row35051Orientation.signs 8 0x542042a7a493a2635263a953a653534154903250a398a395a98585935091)) = box35051_4_gram32_run0 := by decide +kernel

private def box35051_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram32_run0.bind (run row35051Orientation.signs 7 0x542042a7a493a2635263a953a653))).map Grid.toRows)
private def box35051_4_gram32_run8 : Option (Grid 11) := box35051_4_gram32_run8Rows.map Grid.ofRows
private theorem box35051_4_gram32_run8_eq : (box35051_4_gram32_run0.bind (run row35051Orientation.signs 7 0x542042a7a493a2635263a953a653)) = box35051_4_gram32_run8 := by decide +kernel

private theorem box35051_4_gram32_run : box35051_4_gram28_right.bind (run row35051Orientation.signs 15 0x542042a7a493a2635263a953a653534154903250a398a395a98585935091) = box35051_4_gram32_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a493a2635263a953a653534154903250a398a395a98585935091 box35051_4_gram32_run0_eq (box35051_4_gram32_run8_eq)

def box35051_4_gram32 : Tree 11 := .close 15 0x542042a7a493a2635263a953a653534154903250a398a395a98585935091
private theorem box35051_4_gram32_checked : box35051_4_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram32_run (by decide +kernel)

def box35051_4_gram28 : Tree 11 := .split 6 0x80914031a395819343919031 5 9 (-76880130290694) box35051_4_gram29 box35051_4_gram32
private theorem box35051_4_gram28_checked : box35051_4_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram28_run box35051_4_gram28_left_eq box35051_4_gram28_right_eq box35051_4_gram29_checked box35051_4_gram32_checked

def box35051_4_gram26 : Tree 11 := .split 2 0xa9858593 1 9 (68188435317463) box35051_4_gram27 box35051_4_gram28
private theorem box35051_4_gram26_checked : box35051_4_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram26_run box35051_4_gram26_left_eq box35051_4_gram26_right_eq box35051_4_gram27_checked box35051_4_gram28_checked

private def box35051_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram25_right.bind (run row35051Orientation.signs 8 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a9655263a6533250a3988695a98585935091))).map Grid.toRows)
private def box35051_4_gram33_run0 : Option (Grid 11) := box35051_4_gram33_run0Rows.map Grid.ofRows
private theorem box35051_4_gram33_run0_eq : (box35051_4_gram25_right.bind (run row35051Orientation.signs 8 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a9655263a6533250a3988695a98585935091)) = box35051_4_gram33_run0 := by decide +kernel

private def box35051_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram33_run0.bind (run row35051Orientation.signs 8 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a965))).map Grid.toRows)
private def box35051_4_gram33_run8 : Option (Grid 11) := box35051_4_gram33_run8Rows.map Grid.ofRows
private theorem box35051_4_gram33_run8_eq : (box35051_4_gram33_run0.bind (run row35051Orientation.signs 8 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a965)) = box35051_4_gram33_run8 := by decide +kernel

private def box35051_4_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram33_run8.bind (run row35051Orientation.signs 8 0x605360425042428164512130542061a942a78296a195))).map Grid.toRows)
private def box35051_4_gram33_run16 : Option (Grid 11) := box35051_4_gram33_run16Rows.map Grid.ofRows
private theorem box35051_4_gram33_run16_eq : (box35051_4_gram33_run8.bind (run row35051Orientation.signs 8 0x605360425042428164512130542061a942a78296a195)) = box35051_4_gram33_run16 := by decide +kernel

private def box35051_4_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram33_run16.bind (run row35051Orientation.signs 3 0x605360425042))).map Grid.toRows)
private def box35051_4_gram33_run24 : Option (Grid 11) := box35051_4_gram33_run24Rows.map Grid.ofRows
private theorem box35051_4_gram33_run24_eq : (box35051_4_gram33_run16.bind (run row35051Orientation.signs 3 0x605360425042)) = box35051_4_gram33_run24 := by decide +kernel

private theorem box35051_4_gram33_run : box35051_4_gram25_right.bind (run row35051Orientation.signs 27 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a9655263a6533250a3988695a98585935091) = box35051_4_gram33_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a9655263a6533250a3988695a98585935091 box35051_4_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a965 box35051_4_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x605360425042428164512130542061a942a78296a195 box35051_4_gram33_run16_eq (box35051_4_gram33_run24_eq)))

def box35051_4_gram33 : Tree 11 := .close 27 0x605360425042428164512130542061a942a78296a195a493a983a25392534391a398a395a9655263a6533250a3988695a98585935091
private theorem box35051_4_gram33_checked : box35051_4_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram33_run (by decide +kernel)

def box35051_4_gram25 : Tree 11 := .split 0 0x0 5 9 (-52982744496767) box35051_4_gram26 box35051_4_gram33
private theorem box35051_4_gram25_checked : box35051_4_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram25_run box35051_4_gram25_left_eq box35051_4_gram25_right_eq box35051_4_gram26_checked box35051_4_gram33_checked

private theorem box35051_4_gram34_run : box35051_4_gram24_right.bind (run row35051Orientation.signs 0 0x0) = box35051_4_gram24_right :=
  run_from_zero row35051Orientation.signs 0 box35051_4_gram24_right

private def box35051_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram24_right 0 0 5 9 (-52982744496767) false).map Grid.toRows)
private def box35051_4_gram34_left : Option (Grid 11) := box35051_4_gram34_leftRows.map Grid.ofRows
private theorem box35051_4_gram34_left_eq : splitChild? row35051Orientation.signs box35051_4_gram24_right 0 0 5 9 (-52982744496767) false = box35051_4_gram34_left := by decide +kernel

private def box35051_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram24_right 0 0 5 9 (-52982744496767) true).map Grid.toRows)
private def box35051_4_gram34_right : Option (Grid 11) := box35051_4_gram34_rightRows.map Grid.ofRows
private theorem box35051_4_gram34_right_eq : splitChild? row35051Orientation.signs box35051_4_gram24_right 0 0 5 9 (-52982744496767) true = box35051_4_gram34_right := by decide +kernel

private def box35051_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram34_left.bind (run row35051Orientation.signs 3 0xa98585939153))).map Grid.toRows)
private def box35051_4_gram35_run0 : Option (Grid 11) := box35051_4_gram35_run0Rows.map Grid.ofRows
private theorem box35051_4_gram35_run0_eq : (box35051_4_gram34_left.bind (run row35051Orientation.signs 3 0xa98585939153)) = box35051_4_gram35_run0 := by decide +kernel

private theorem box35051_4_gram35_run : box35051_4_gram34_left.bind (run row35051Orientation.signs 3 0xa98585939153) = box35051_4_gram35_run0 :=
  box35051_4_gram35_run0_eq

private def box35051_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram35_run0 0 0 1 9 (150260495515026) false).map Grid.toRows)
private def box35051_4_gram35_left : Option (Grid 11) := box35051_4_gram35_leftRows.map Grid.ofRows
private theorem box35051_4_gram35_left_eq : splitChild? row35051Orientation.signs box35051_4_gram35_run0 0 0 1 9 (150260495515026) false = box35051_4_gram35_left := by decide +kernel

private def box35051_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram35_run0 0 0 1 9 (150260495515026) true).map Grid.toRows)
private def box35051_4_gram35_right : Option (Grid 11) := box35051_4_gram35_rightRows.map Grid.ofRows
private theorem box35051_4_gram35_right_eq : splitChild? row35051Orientation.signs box35051_4_gram35_run0 0 0 1 9 (150260495515026) true = box35051_4_gram35_right := by decide +kernel

private def box35051_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram35_left.bind (run row35051Orientation.signs 8 0x40318490a1934381a398a39581938043439150919031))).map Grid.toRows)
private def box35051_4_gram36_run0 : Option (Grid 11) := box35051_4_gram36_run0Rows.map Grid.ofRows
private theorem box35051_4_gram36_run0_eq : (box35051_4_gram35_left.bind (run row35051Orientation.signs 8 0x40318490a1934381a398a39581938043439150919031)) = box35051_4_gram36_run0 := by decide +kernel

private def box35051_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram36_run0.bind (run row35051Orientation.signs 3 0x40318490a193))).map Grid.toRows)
private def box35051_4_gram36_run8 : Option (Grid 11) := box35051_4_gram36_run8Rows.map Grid.ofRows
private theorem box35051_4_gram36_run8_eq : (box35051_4_gram36_run0.bind (run row35051Orientation.signs 3 0x40318490a193)) = box35051_4_gram36_run8 := by decide +kernel

private theorem box35051_4_gram36_run : box35051_4_gram35_left.bind (run row35051Orientation.signs 11 0x40318490a1934381a398a39581938043439150919031) = box35051_4_gram36_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x40318490a1934381a398a39581938043439150919031 box35051_4_gram36_run0_eq (box35051_4_gram36_run8_eq)

private def box35051_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram36_run8 0 0 5 9 (-76880130290694) false).map Grid.toRows)
private def box35051_4_gram36_left : Option (Grid 11) := box35051_4_gram36_leftRows.map Grid.ofRows
private theorem box35051_4_gram36_left_eq : splitChild? row35051Orientation.signs box35051_4_gram36_run8 0 0 5 9 (-76880130290694) false = box35051_4_gram36_left := by decide +kernel

private def box35051_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_4_gram36_run8 0 0 5 9 (-76880130290694) true).map Grid.toRows)
private def box35051_4_gram36_right : Option (Grid 11) := box35051_4_gram36_rightRows.map Grid.ofRows
private theorem box35051_4_gram36_right_eq : splitChild? row35051Orientation.signs box35051_4_gram36_run8 0 0 5 9 (-76880130290694) true = box35051_4_gram36_right := by decide +kernel

private def box35051_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram36_left.bind (run row35051Orientation.signs 8 0x4362645254323240642042a7a263a49060a9a398a695a095a9858593425354915091a051))).map Grid.toRows)
private def box35051_4_gram37_run0 : Option (Grid 11) := box35051_4_gram37_run0Rows.map Grid.ofRows
private theorem box35051_4_gram37_run0_eq : (box35051_4_gram36_left.bind (run row35051Orientation.signs 8 0x4362645254323240642042a7a263a49060a9a398a695a095a9858593425354915091a051)) = box35051_4_gram37_run0 := by decide +kernel

private def box35051_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram37_run0.bind (run row35051Orientation.signs 8 0x4362645254323240642042a7a263a49060a9a398))).map Grid.toRows)
private def box35051_4_gram37_run8 : Option (Grid 11) := box35051_4_gram37_run8Rows.map Grid.ofRows
private theorem box35051_4_gram37_run8_eq : (box35051_4_gram37_run0.bind (run row35051Orientation.signs 8 0x4362645254323240642042a7a263a49060a9a398)) = box35051_4_gram37_run8 := by decide +kernel

private def box35051_4_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram37_run8.bind (run row35051Orientation.signs 2 0x43626452))).map Grid.toRows)
private def box35051_4_gram37_run16 : Option (Grid 11) := box35051_4_gram37_run16Rows.map Grid.ofRows
private theorem box35051_4_gram37_run16_eq : (box35051_4_gram37_run8.bind (run row35051Orientation.signs 2 0x43626452)) = box35051_4_gram37_run16 := by decide +kernel

private theorem box35051_4_gram37_run : box35051_4_gram36_left.bind (run row35051Orientation.signs 18 0x4362645254323240642042a7a263a49060a9a398a695a095a9858593425354915091a051) = box35051_4_gram37_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x4362645254323240642042a7a263a49060a9a398a695a095a9858593425354915091a051 box35051_4_gram37_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x4362645254323240642042a7a263a49060a9a398 box35051_4_gram37_run8_eq (box35051_4_gram37_run16_eq))

def box35051_4_gram37 : Tree 11 := .close 18 0x4362645254323240642042a7a263a49060a9a398a695a095a9858593425354915091a051
private theorem box35051_4_gram37_checked : box35051_4_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box35051_4_gram37_run (by decide +kernel)

private def box35051_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram36_right.bind (run row35051Orientation.signs 8 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a39882968695a395a095a98585939253a051))).map Grid.toRows)
private def box35051_4_gram38_run0 : Option (Grid 11) := box35051_4_gram38_run0Rows.map Grid.ofRows
private theorem box35051_4_gram38_run0_eq : (box35051_4_gram36_right.bind (run row35051Orientation.signs 8 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a39882968695a395a095a98585939253a051)) = box35051_4_gram38_run0 := by decide +kernel

private def box35051_4_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram38_run0.bind (run row35051Orientation.signs 8 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a398))).map Grid.toRows)
private def box35051_4_gram38_run8 : Option (Grid 11) := box35051_4_gram38_run8Rows.map Grid.ofRows
private theorem box35051_4_gram38_run8_eq : (box35051_4_gram38_run0.bind (run row35051Orientation.signs 8 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a398)) = box35051_4_gram38_run8 := by decide +kernel

private def box35051_4_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram38_run8.bind (run row35051Orientation.signs 8 0x62535243546264324281829092403240642060a9))).map Grid.toRows)
private def box35051_4_gram38_run16 : Option (Grid 11) := box35051_4_gram38_run16Rows.map Grid.ofRows
private theorem box35051_4_gram38_run16_eq : (box35051_4_gram38_run8.bind (run row35051Orientation.signs 8 0x62535243546264324281829092403240642060a9)) = box35051_4_gram38_run16 := by decide +kernel

private def box35051_4_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram38_run16.bind (run row35051Orientation.signs 2 0x62535243))).map Grid.toRows)
private def box35051_4_gram38_run24 : Option (Grid 11) := box35051_4_gram38_run24Rows.map Grid.ofRows
private theorem box35051_4_gram38_run24_eq : (box35051_4_gram38_run16.bind (run row35051Orientation.signs 2 0x62535243)) = box35051_4_gram38_run24 := by decide +kernel

private theorem box35051_4_gram38_run : box35051_4_gram36_right.bind (run row35051Orientation.signs 26 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a39882968695a395a095a98585939253a051) = box35051_4_gram38_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a39882968695a395a095a98585939253a051 box35051_4_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a398 box35051_4_gram38_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x62535243546264324281829092403240642060a9 box35051_4_gram38_run16_eq (box35051_4_gram38_run24_eq)))

def box35051_4_gram38 : Tree 11 := .close 26 0x62535243546264324281829092403240642060a942a7a695a095a983a263a653a490a39882968695a395a095a98585939253a051
private theorem box35051_4_gram38_checked : box35051_4_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram38_run (by decide +kernel)

def box35051_4_gram36 : Tree 11 := .split 11 0x40318490a1934381a398a39581938043439150919031 5 9 (-76880130290694) box35051_4_gram37 box35051_4_gram38
private theorem box35051_4_gram36_checked : box35051_4_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram36_run box35051_4_gram36_left_eq box35051_4_gram36_right_eq box35051_4_gram37_checked box35051_4_gram38_checked

private def box35051_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram35_right.bind (run row35051Orientation.signs 8 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a39581936193925380434391509195319031))).map Grid.toRows)
private def box35051_4_gram39_run0 : Option (Grid 11) := box35051_4_gram39_run0Rows.map Grid.ofRows
private theorem box35051_4_gram39_run0_eq : (box35051_4_gram35_right.bind (run row35051Orientation.signs 8 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a39581936193925380434391509195319031)) = box35051_4_gram39_run0 := by decide +kernel

private def box35051_4_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram39_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a395))).map Grid.toRows)
private def box35051_4_gram39_run8 : Option (Grid 11) := box35051_4_gram39_run8Rows.map Grid.ofRows
private theorem box35051_4_gram39_run8_eq : (box35051_4_gram39_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a395)) = box35051_4_gram39_run8 := by decide +kernel

private def box35051_4_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram39_run8.bind (run row35051Orientation.signs 8 0x42a7a274a2533261a480428021808230a3988296a095))).map Grid.toRows)
private def box35051_4_gram39_run16 : Option (Grid 11) := box35051_4_gram39_run16Rows.map Grid.ofRows
private theorem box35051_4_gram39_run16_eq : (box35051_4_gram39_run8.bind (run row35051Orientation.signs 8 0x42a7a274a2533261a480428021808230a3988296a095)) = box35051_4_gram39_run16 := by decide +kernel

private def box35051_4_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram39_run16.bind (run row35051Orientation.signs 3 0x42a7a274a253))).map Grid.toRows)
private def box35051_4_gram39_run24 : Option (Grid 11) := box35051_4_gram39_run24Rows.map Grid.ofRows
private theorem box35051_4_gram39_run24_eq : (box35051_4_gram39_run16.bind (run row35051Orientation.signs 3 0x42a7a274a253)) = box35051_4_gram39_run24 := by decide +kernel

private theorem box35051_4_gram39_run : box35051_4_gram35_right.bind (run row35051Orientation.signs 27 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a39581936193925380434391509195319031) = box35051_4_gram39_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a39581936193925380434391509195319031 box35051_4_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a395 box35051_4_gram39_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x42a7a274a2533261a480428021808230a3988296a095 box35051_4_gram39_run16_eq (box35051_4_gram39_run24_eq)))

def box35051_4_gram39 : Tree 11 := .close 27 0x42a7a274a2533261a480428021808230a3988296a095a983a0838691408180318490a398a39581936193925380434391509195319031
private theorem box35051_4_gram39_checked : box35051_4_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram39_run (by decide +kernel)

def box35051_4_gram35 : Tree 11 := .split 3 0xa98585939153 1 9 (150260495515026) box35051_4_gram36 box35051_4_gram39
private theorem box35051_4_gram35_checked : box35051_4_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box35051_4_gram35_run box35051_4_gram35_left_eq box35051_4_gram35_right_eq box35051_4_gram36_checked box35051_4_gram39_checked

private def box35051_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram34_right.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398a395a965a653a3988695a98585939253))).map Grid.toRows)
private def box35051_4_gram40_run0 : Option (Grid 11) := box35051_4_gram40_run0Rows.map Grid.ofRows
private theorem box35051_4_gram40_run0_eq : (box35051_4_gram34_right.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398a395a965a653a3988695a98585939253)) = box35051_4_gram40_run0 := by decide +kernel

private def box35051_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram40_run0.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398))).map Grid.toRows)
private def box35051_4_gram40_run8 : Option (Grid 11) := box35051_4_gram40_run8Rows.map Grid.ofRows
private theorem box35051_4_gram40_run8_eq : (box35051_4_gram40_run0.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398)) = box35051_4_gram40_run8 := by decide +kernel

private def box35051_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram40_run8.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983))).map Grid.toRows)
private def box35051_4_gram40_run16 : Option (Grid 11) := box35051_4_gram40_run16Rows.map Grid.ofRows
private theorem box35051_4_gram40_run16_eq : (box35051_4_gram40_run8.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983)) = box35051_4_gram40_run16 := by decide +kernel

private def box35051_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram40_run16.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153))).map Grid.toRows)
private def box35051_4_gram40_run24 : Option (Grid 11) := box35051_4_gram40_run24Rows.map Grid.ofRows
private theorem box35051_4_gram40_run24_eq : (box35051_4_gram40_run16.bind (run row35051Orientation.signs 8 0x63212130321061a5a695218495a38193a153)) = box35051_4_gram40_run24 := by decide +kernel

private def box35051_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_4_gram40_run24.bind (run row35051Orientation.signs 1 0x6321))).map Grid.toRows)
private def box35051_4_gram40_run32 : Option (Grid 11) := box35051_4_gram40_run32Rows.map Grid.ofRows
private theorem box35051_4_gram40_run32_eq : (box35051_4_gram40_run24.bind (run row35051Orientation.signs 1 0x6321)) = box35051_4_gram40_run32 := by decide +kernel

private theorem box35051_4_gram40_run : box35051_4_gram34_right.bind (run row35051Orientation.signs 33 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398a395a965a653a3988695a98585939253) = box35051_4_gram40_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398a395a965a653a3988695a98585939253 box35051_4_gram40_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398 box35051_4_gram40_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983 box35051_4_gram40_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x63212130321061a5a695218495a38193a153 box35051_4_gram40_run24_eq (box35051_4_gram40_run32_eq))))

def box35051_4_gram40 : Tree 11 := .close 33 0x63212130321061a5a695218495a38193a153915353a9a39842a7a2968296a193a983a653a490a398a395a095a983a083a398a395a965a653a3988695a98585939253
private theorem box35051_4_gram40_checked : box35051_4_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box35051_4_gram40_run (by decide +kernel)

def box35051_4_gram34 : Tree 11 := .split 0 0x0 5 9 (-52982744496767) box35051_4_gram35 box35051_4_gram40
private theorem box35051_4_gram34_checked : box35051_4_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram34_run box35051_4_gram34_left_eq box35051_4_gram34_right_eq box35051_4_gram35_checked box35051_4_gram40_checked

def box35051_4_gram24 : Tree 11 := .split 0 0x0 1 9 (110914643298418) box35051_4_gram25 box35051_4_gram34
private theorem box35051_4_gram24_checked : box35051_4_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_4_gram24_run box35051_4_gram24_left_eq box35051_4_gram24_right_eq box35051_4_gram25_checked box35051_4_gram34_checked

def box35051_4_gram0 : Tree 11 := .split 14 0x5263321021303210213032102130321021303210a398918495636153 5 9 (-100777516084621) box35051_4_gram1 box35051_4_gram24
private theorem box35051_4_gram0_checked : box35051_4_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_4_start = true :=
  Tree.checkToFrom_split_eq box35051_4_gram0_run box35051_4_gram0_left_eq box35051_4_gram0_right_eq box35051_4_gram1_checked box35051_4_gram24_checked

def box35051_4 : CoherenceTree 11 := .box box35051_4_gram0

theorem box35051_4_checked : box35051_4.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box35051_4_gram0)
    box35051_4_start_eq box35051_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
