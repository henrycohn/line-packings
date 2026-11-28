module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14881_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box14881_0_start : Option (Grid 12) := box14881_0_startRows.map Grid.ofRows
private theorem box14881_0_start_eq : (some (angleStart row14881Pattern row14881Cuts (203787883138514, 204157319045446))) = box14881_0_start := by decide +kernel

private def box14881_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_start.bind (run row14881Orientation.signs 20 0xb285321082b521303210b2852130321021303210b34021303210b09782b55183b081408121303210))).map Grid.toRows)
private def box14881_0_gram0_run0 : Option (Grid 12) := box14881_0_gram0_run0Rows.map Grid.ofRows
private theorem box14881_0_gram0_run0_eq : (box14881_0_start.bind (run row14881Orientation.signs 20 0xb285321082b521303210b2852130321021303210b34021303210b09782b55183b081408121303210)) = box14881_0_gram0_run0 := by decide +kernel

private theorem box14881_0_gram0_run : box14881_0_start.bind (run row14881Orientation.signs 20 0xb285321082b521303210b2852130321021303210b34021303210b09782b55183b081408121303210) = box14881_0_gram0_run0 :=
  box14881_0_gram0_run0_eq

private def box14881_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram0_run0 0 0 1 11 (115123421517317) false).map Grid.toRows)
private def box14881_0_gram0_left : Option (Grid 12) := box14881_0_gram0_leftRows.map Grid.ofRows
private theorem box14881_0_gram0_left_eq : splitChild? row14881Orientation.signs box14881_0_gram0_run0 0 0 1 11 (115123421517317) false = box14881_0_gram0_left := by decide +kernel

private def box14881_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram0_run0 0 0 1 11 (115123421517317) true).map Grid.toRows)
private def box14881_0_gram0_right : Option (Grid 12) := box14881_0_gram0_rightRows.map Grid.ofRows
private theorem box14881_0_gram0_right_eq : splitChild? row14881Orientation.signs box14881_0_gram0_run0 0 0 1 11 (115123421517317) true = box14881_0_gram0_right := by decide +kernel

private theorem box14881_0_gram1_run : box14881_0_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_0_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_0_gram0_left

private def box14881_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram0_left 0 0 3 11 (-117079966341981) false).map Grid.toRows)
private def box14881_0_gram1_left : Option (Grid 12) := box14881_0_gram1_leftRows.map Grid.ofRows
private theorem box14881_0_gram1_left_eq : splitChild? row14881Orientation.signs box14881_0_gram0_left 0 0 3 11 (-117079966341981) false = box14881_0_gram1_left := by decide +kernel

private def box14881_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram0_left 0 0 3 11 (-117079966341981) true).map Grid.toRows)
private def box14881_0_gram1_right : Option (Grid 12) := box14881_0_gram1_rightRows.map Grid.ofRows
private theorem box14881_0_gram1_right_eq : splitChild? row14881Orientation.signs box14881_0_gram0_left 0 0 3 11 (-117079966341981) true = box14881_0_gram1_right := by decide +kernel

private def box14881_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram1_left.bind (run row14881Orientation.signs 32 0xb93292b0b980b28032b882b5b285b0938073b05282b0b980b250923050b8b09782b587b3b0939783807350b2b980b38787b3b0938073b390b980b09787b3b09397838073b390b98087b3b093))).map Grid.toRows)
private def box14881_0_gram2_run0 : Option (Grid 12) := box14881_0_gram2_run0Rows.map Grid.ofRows
private theorem box14881_0_gram2_run0_eq : (box14881_0_gram1_left.bind (run row14881Orientation.signs 32 0xb93292b0b980b28032b882b5b285b0938073b05282b0b980b250923050b8b09782b587b3b0939783807350b2b980b38787b3b0938073b390b980b09787b3b09397838073b390b98087b3b093)) = box14881_0_gram2_run0 := by decide +kernel

private def box14881_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram2_run0.bind (run row14881Orientation.signs 6 0xb93292b0b980b28032b882b5))).map Grid.toRows)
private def box14881_0_gram2_run32 : Option (Grid 12) := box14881_0_gram2_run32Rows.map Grid.ofRows
private theorem box14881_0_gram2_run32_eq : (box14881_0_gram2_run0.bind (run row14881Orientation.signs 6 0xb93292b0b980b28032b882b5)) = box14881_0_gram2_run32 := by decide +kernel

private theorem box14881_0_gram2_run : box14881_0_gram1_left.bind (run row14881Orientation.signs 38 0xb93292b0b980b28032b882b5b285b0938073b05282b0b980b250923050b8b09782b587b3b0939783807350b2b980b38787b3b0938073b390b980b09787b3b09397838073b390b98087b3b093) = box14881_0_gram2_run32 :=
  run_from_eq row14881Orientation.signs 32 6 0xb93292b0b980b28032b882b5b285b0938073b05282b0b980b250923050b8b09782b587b3b0939783807350b2b980b38787b3b0938073b390b980b09787b3b09397838073b390b98087b3b093 box14881_0_gram2_run0_eq (box14881_0_gram2_run32_eq)

def box14881_0_gram2 : Tree 12 := .close 38 0xb93292b0b980b28032b882b5b285b0938073b05282b0b980b250923050b8b09782b587b3b0939783807350b2b980b38787b3b0938073b390b980b09787b3b09397838073b390b98087b3b093
private theorem box14881_0_gram2_checked : box14881_0_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram2_run (by decide +kernel)

private theorem box14881_0_gram3_run : box14881_0_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_0_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_0_gram1_right

private def box14881_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram1_right 0 0 3 11 (-81127082074371) false).map Grid.toRows)
private def box14881_0_gram3_left : Option (Grid 12) := box14881_0_gram3_leftRows.map Grid.ofRows
private theorem box14881_0_gram3_left_eq : splitChild? row14881Orientation.signs box14881_0_gram1_right 0 0 3 11 (-81127082074371) false = box14881_0_gram3_left := by decide +kernel

private def box14881_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram1_right 0 0 3 11 (-81127082074371) true).map Grid.toRows)
private def box14881_0_gram3_right : Option (Grid 12) := box14881_0_gram3_rightRows.map Grid.ofRows
private theorem box14881_0_gram3_right_eq : splitChild? row14881Orientation.signs box14881_0_gram1_right 0 0 3 11 (-81127082074371) true = box14881_0_gram3_right := by decide +kernel

private def box14881_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram3_left.bind (run row14881Orientation.signs 12 0x6120b052605297838073507387b153b8b19787b3b093b983))).map Grid.toRows)
private def box14881_0_gram4_run0 : Option (Grid 12) := box14881_0_gram4_run0Rows.map Grid.ofRows
private theorem box14881_0_gram4_run0_eq : (box14881_0_gram3_left.bind (run row14881Orientation.signs 12 0x6120b052605297838073507387b153b8b19787b3b093b983)) = box14881_0_gram4_run0 := by decide +kernel

private theorem box14881_0_gram4_run : box14881_0_gram3_left.bind (run row14881Orientation.signs 12 0x6120b052605297838073507387b153b8b19787b3b093b983) = box14881_0_gram4_run0 :=
  box14881_0_gram4_run0_eq

private def box14881_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram4_run0 0 0 1 11 (85727341350868) false).map Grid.toRows)
private def box14881_0_gram4_left : Option (Grid 12) := box14881_0_gram4_leftRows.map Grid.ofRows
private theorem box14881_0_gram4_left_eq : splitChild? row14881Orientation.signs box14881_0_gram4_run0 0 0 1 11 (85727341350868) false = box14881_0_gram4_left := by decide +kernel

private def box14881_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram4_run0 0 0 1 11 (85727341350868) true).map Grid.toRows)
private def box14881_0_gram4_right : Option (Grid 12) := box14881_0_gram4_rightRows.map Grid.ofRows
private theorem box14881_0_gram4_right_eq : splitChild? row14881Orientation.signs box14881_0_gram4_run0 0 0 1 11 (85727341350868) true = box14881_0_gram4_right := by decide +kernel

private def box14881_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram4_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_0_gram5_run0 : Option (Grid 12) := box14881_0_gram5_run0Rows.map Grid.ofRows
private theorem box14881_0_gram5_run0_eq : (box14881_0_gram4_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_0_gram5_run0 := by decide +kernel

private theorem box14881_0_gram5_run : box14881_0_gram4_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_0_gram5_run0 :=
  box14881_0_gram5_run0_eq

def box14881_0_gram5 : Tree 12 := .close 2 0xb081b031
private theorem box14881_0_gram5_checked : box14881_0_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram5_run (by decide +kernel)

private def box14881_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram4_right.bind (run row14881Orientation.signs 15 0x9480408184b0a184408184b0408184b0408184b06153408184b051b8b081))).map Grid.toRows)
private def box14881_0_gram6_run0 : Option (Grid 12) := box14881_0_gram6_run0Rows.map Grid.ofRows
private theorem box14881_0_gram6_run0_eq : (box14881_0_gram4_right.bind (run row14881Orientation.signs 15 0x9480408184b0a184408184b0408184b0408184b06153408184b051b8b081)) = box14881_0_gram6_run0 := by decide +kernel

private theorem box14881_0_gram6_run : box14881_0_gram4_right.bind (run row14881Orientation.signs 15 0x9480408184b0a184408184b0408184b0408184b06153408184b051b8b081) = box14881_0_gram6_run0 :=
  box14881_0_gram6_run0_eq

private def box14881_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram6_run0 0 0 3 11 (-99103524208176) false).map Grid.toRows)
private def box14881_0_gram6_left : Option (Grid 12) := box14881_0_gram6_leftRows.map Grid.ofRows
private theorem box14881_0_gram6_left_eq : splitChild? row14881Orientation.signs box14881_0_gram6_run0 0 0 3 11 (-99103524208176) false = box14881_0_gram6_left := by decide +kernel

private def box14881_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram6_run0 0 0 3 11 (-99103524208176) true).map Grid.toRows)
private def box14881_0_gram6_right : Option (Grid 12) := box14881_0_gram6_rightRows.map Grid.ofRows
private theorem box14881_0_gram6_right_eq : splitChild? row14881Orientation.signs box14881_0_gram6_run0 0 0 3 11 (-99103524208176) true = box14881_0_gram6_right := by decide +kernel

private def box14881_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram6_left.bind (run row14881Orientation.signs 32 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a184819386739173b05350b2b0526052867194b084b094806480b2506397b09795b397837183b083908381738073507350b24081867184b075b853b886b787b3b093b983))).map Grid.toRows)
private def box14881_0_gram7_run0 : Option (Grid 12) := box14881_0_gram7_run0Rows.map Grid.ofRows
private theorem box14881_0_gram7_run0_eq : (box14881_0_gram6_left.bind (run row14881Orientation.signs 32 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a184819386739173b05350b2b0526052867194b084b094806480b2506397b09795b397837183b083908381738073507350b24081867184b075b853b886b787b3b093b983)) = box14881_0_gram7_run0 := by decide +kernel

private def box14881_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram7_run0.bind (run row14881Orientation.signs 21 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a1848193))).map Grid.toRows)
private def box14881_0_gram7_run32 : Option (Grid 12) := box14881_0_gram7_run32Rows.map Grid.ofRows
private theorem box14881_0_gram7_run32_eq : (box14881_0_gram7_run0.bind (run row14881Orientation.signs 21 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a1848193)) = box14881_0_gram7_run32 := by decide +kernel

private theorem box14881_0_gram7_run : box14881_0_gram6_left.bind (run row14881Orientation.signs 53 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a184819386739173b05350b2b0526052867194b084b094806480b2506397b09795b397837183b083908381738073507350b24081867184b075b853b886b787b3b093b983) = box14881_0_gram7_run32 :=
  run_from_eq row14881Orientation.signs 32 21 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a184819386739173b05350b2b0526052867194b084b094806480b2506397b09795b397837183b083908381738073507350b24081867184b075b853b886b787b3b093b983 box14881_0_gram7_run0_eq (box14881_0_gram7_run32_eq)

def box14881_0_gram7 : Tree 12 := .close 53 0x605260818671862186b082b021b0b6906180b25061505130652060b950b8659796a461a4a194a184819386739173b05350b2b0526052867194b084b094806480b2506397b09795b397837183b083908381738073507350b24081867184b075b853b886b787b3b093b983
private theorem box14881_0_gram7_checked : box14881_0_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram7_run (by decide +kernel)

private def box14881_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram6_right.bind (run row14881Orientation.signs 32 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b0814081867194b084b092b082b042b032b0948064802180b09782b596a461a4a19495b375b392b3978380735073b253867194b0648070b975b853b886b7928587b395b3b983))).map Grid.toRows)
private def box14881_0_gram8_run0 : Option (Grid 12) := box14881_0_gram8_run0Rows.map Grid.ofRows
private theorem box14881_0_gram8_run0_eq : (box14881_0_gram6_right.bind (run row14881Orientation.signs 32 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b0814081867194b084b092b082b042b032b0948064802180b09782b596a461a4a19495b375b392b3978380735073b253867194b0648070b975b853b886b7928587b395b3b983)) = box14881_0_gram8_run0 := by decide +kernel

private def box14881_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram8_run0.bind (run row14881Orientation.signs 32 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b08140818671))).map Grid.toRows)
private def box14881_0_gram8_run32 : Option (Grid 12) := box14881_0_gram8_run32Rows.map Grid.ofRows
private theorem box14881_0_gram8_run32_eq : (box14881_0_gram8_run0.bind (run row14881Orientation.signs 32 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b08140818671)) = box14881_0_gram8_run32 := by decide +kernel

private def box14881_0_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram8_run32.bind (run row14881Orientation.signs 8 0x65736582637286528642634282b1b281))).map Grid.toRows)
private def box14881_0_gram8_run64 : Option (Grid 12) := box14881_0_gram8_run64Rows.map Grid.ofRows
private theorem box14881_0_gram8_run64_eq : (box14881_0_gram8_run32.bind (run row14881Orientation.signs 8 0x65736582637286528642634282b1b281)) = box14881_0_gram8_run64 := by decide +kernel

private theorem box14881_0_gram8_run : box14881_0_gram6_right.bind (run row14881Orientation.signs 72 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b0814081867194b084b092b082b042b032b0948064802180b09782b596a461a4a19495b375b392b3978380735073b253867194b0648070b975b853b886b7928587b395b3b983) = box14881_0_gram8_run64 :=
  run_from_eq row14881Orientation.signs 32 40 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b0814081867194b084b092b082b042b032b0948064802180b09782b596a461a4a19495b375b392b3978380735073b253867194b0648070b975b853b886b7928587b395b3b983 box14881_0_gram8_run0_eq (run_from_eq row14881Orientation.signs 32 8 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b08140818671 box14881_0_gram8_run32_eq (box14881_0_gram8_run64_eq))

def box14881_0_gram8 : Tree 12 := .close 72 0x65736582637286528642634282b1b281728142818671432184b043b042b032b064804280618021306120321072b964a932b821b882b5967596a481939173b253659296528652b0526052b0814081867194b084b092b082b042b032b0948064802180b09782b596a461a4a19495b375b392b3978380735073b253867194b0648070b975b853b886b7928587b395b3b983
private theorem box14881_0_gram8_checked : box14881_0_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram8_run (by decide +kernel)

def box14881_0_gram6 : Tree 12 := .split 15 0x9480408184b0a184408184b0408184b0408184b06153408184b051b8b081 3 11 (-99103524208176) box14881_0_gram7 box14881_0_gram8
private theorem box14881_0_gram6_checked : box14881_0_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram6_run box14881_0_gram6_left_eq box14881_0_gram6_right_eq box14881_0_gram7_checked box14881_0_gram8_checked

def box14881_0_gram4 : Tree 12 := .split 12 0x6120b052605297838073507387b153b8b19787b3b093b983 1 11 (85727341350868) box14881_0_gram5 box14881_0_gram6
private theorem box14881_0_gram4_checked : box14881_0_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_0_gram4_run box14881_0_gram4_left_eq box14881_0_gram4_right_eq box14881_0_gram5_checked box14881_0_gram6_checked

private def box14881_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973))).map Grid.toRows)
private def box14881_0_gram9_run0 : Option (Grid 12) := box14881_0_gram9_run0Rows.map Grid.ofRows
private theorem box14881_0_gram9_run0_eq : (box14881_0_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973)) = box14881_0_gram9_run0 := by decide +kernel

private theorem box14881_0_gram9_run : box14881_0_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973) = box14881_0_gram9_run0 :=
  box14881_0_gram9_run0_eq

def box14881_0_gram9 : Tree 12 := .close 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973
private theorem box14881_0_gram9_checked : box14881_0_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram9_run (by decide +kernel)

def box14881_0_gram3 : Tree 12 := .split 0 0x0 3 11 (-81127082074371) box14881_0_gram4 box14881_0_gram9
private theorem box14881_0_gram3_checked : box14881_0_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram3_run box14881_0_gram3_left_eq box14881_0_gram3_right_eq box14881_0_gram4_checked box14881_0_gram9_checked

def box14881_0_gram1 : Tree 12 := .split 0 0x0 3 11 (-117079966341981) box14881_0_gram2 box14881_0_gram3
private theorem box14881_0_gram1_checked : box14881_0_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_0_gram1_run box14881_0_gram1_left_eq box14881_0_gram1_right_eq box14881_0_gram2_checked box14881_0_gram3_checked

private theorem box14881_0_gram10_run : box14881_0_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_0_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_0_gram0_right

private def box14881_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram0_right 0 0 3 11 (-98602766383525) false).map Grid.toRows)
private def box14881_0_gram10_left : Option (Grid 12) := box14881_0_gram10_leftRows.map Grid.ofRows
private theorem box14881_0_gram10_left_eq : splitChild? row14881Orientation.signs box14881_0_gram0_right 0 0 3 11 (-98602766383525) false = box14881_0_gram10_left := by decide +kernel

private def box14881_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram0_right 0 0 3 11 (-98602766383525) true).map Grid.toRows)
private def box14881_0_gram10_right : Option (Grid 12) := box14881_0_gram10_rightRows.map Grid.ofRows
private theorem box14881_0_gram10_right_eq : splitChild? row14881Orientation.signs box14881_0_gram0_right 0 0 3 11 (-98602766383525) true = box14881_0_gram10_right := by decide +kernel

private def box14881_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram10_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_0_gram11_run0 : Option (Grid 12) := box14881_0_gram11_run0Rows.map Grid.ofRows
private theorem box14881_0_gram11_run0_eq : (box14881_0_gram10_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_0_gram11_run0 := by decide +kernel

private theorem box14881_0_gram11_run : box14881_0_gram10_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_0_gram11_run0 :=
  box14881_0_gram11_run0_eq

def box14881_0_gram11 : Tree 12 := .close 1 0xb031
private theorem box14881_0_gram11_checked : box14881_0_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram11_run (by decide +kernel)

private theorem box14881_0_gram12_run : box14881_0_gram10_right.bind (run row14881Orientation.signs 0 0x0) = box14881_0_gram10_right :=
  run_from_zero row14881Orientation.signs 0 box14881_0_gram10_right

private def box14881_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram10_right 0 0 1 11 (149450105650245) false).map Grid.toRows)
private def box14881_0_gram12_left : Option (Grid 12) := box14881_0_gram12_leftRows.map Grid.ofRows
private theorem box14881_0_gram12_left_eq : splitChild? row14881Orientation.signs box14881_0_gram10_right 0 0 1 11 (149450105650245) false = box14881_0_gram12_left := by decide +kernel

private def box14881_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram10_right 0 0 1 11 (149450105650245) true).map Grid.toRows)
private def box14881_0_gram12_right : Option (Grid 12) := box14881_0_gram12_rightRows.map Grid.ofRows
private theorem box14881_0_gram12_right_eq : splitChild? row14881Orientation.signs box14881_0_gram10_right 0 0 1 11 (149450105650245) true = box14881_0_gram12_right := by decide +kernel

private theorem box14881_0_gram13_run : box14881_0_gram12_left.bind (run row14881Orientation.signs 0 0x0) = box14881_0_gram12_left :=
  run_from_zero row14881Orientation.signs 0 box14881_0_gram12_left

private def box14881_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram12_left 0 0 3 11 (-72191519238750) false).map Grid.toRows)
private def box14881_0_gram13_left : Option (Grid 12) := box14881_0_gram13_leftRows.map Grid.ofRows
private theorem box14881_0_gram13_left_eq : splitChild? row14881Orientation.signs box14881_0_gram12_left 0 0 3 11 (-72191519238750) false = box14881_0_gram13_left := by decide +kernel

private def box14881_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram12_left 0 0 3 11 (-72191519238750) true).map Grid.toRows)
private def box14881_0_gram13_right : Option (Grid 12) := box14881_0_gram13_rightRows.map Grid.ofRows
private theorem box14881_0_gram13_right_eq : splitChild? row14881Orientation.signs box14881_0_gram12_left 0 0 3 11 (-72191519238750) true = box14881_0_gram13_right := by decide +kernel

private def box14881_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram13_left.bind (run row14881Orientation.signs 8 0xb0526052507353b8928595b3b093b983))).map Grid.toRows)
private def box14881_0_gram14_run0 : Option (Grid 12) := box14881_0_gram14_run0Rows.map Grid.ofRows
private theorem box14881_0_gram14_run0_eq : (box14881_0_gram13_left.bind (run row14881Orientation.signs 8 0xb0526052507353b8928595b3b093b983)) = box14881_0_gram14_run0 := by decide +kernel

private theorem box14881_0_gram14_run : box14881_0_gram13_left.bind (run row14881Orientation.signs 8 0xb0526052507353b8928595b3b093b983) = box14881_0_gram14_run0 :=
  box14881_0_gram14_run0_eq

private def box14881_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram14_run0 0 0 1 11 (132286763583781) false).map Grid.toRows)
private def box14881_0_gram14_left : Option (Grid 12) := box14881_0_gram14_leftRows.map Grid.ofRows
private theorem box14881_0_gram14_left_eq : splitChild? row14881Orientation.signs box14881_0_gram14_run0 0 0 1 11 (132286763583781) false = box14881_0_gram14_left := by decide +kernel

private def box14881_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram14_run0 0 0 1 11 (132286763583781) true).map Grid.toRows)
private def box14881_0_gram14_right : Option (Grid 12) := box14881_0_gram14_rightRows.map Grid.ofRows
private theorem box14881_0_gram14_right_eq : splitChild? row14881Orientation.signs box14881_0_gram14_run0 0 0 1 11 (132286763583781) true = box14881_0_gram14_right := by decide +kernel

private def box14881_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram14_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_0_gram15_run0 : Option (Grid 12) := box14881_0_gram15_run0Rows.map Grid.ofRows
private theorem box14881_0_gram15_run0_eq : (box14881_0_gram14_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_0_gram15_run0 := by decide +kernel

private theorem box14881_0_gram15_run : box14881_0_gram14_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_0_gram15_run0 :=
  box14881_0_gram15_run0_eq

private def box14881_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram15_run0 0 0 3 11 (-85397142811138) false).map Grid.toRows)
private def box14881_0_gram15_left : Option (Grid 12) := box14881_0_gram15_leftRows.map Grid.ofRows
private theorem box14881_0_gram15_left_eq : splitChild? row14881Orientation.signs box14881_0_gram15_run0 0 0 3 11 (-85397142811138) false = box14881_0_gram15_left := by decide +kernel

private def box14881_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram15_run0 0 0 3 11 (-85397142811138) true).map Grid.toRows)
private def box14881_0_gram15_right : Option (Grid 12) := box14881_0_gram15_rightRows.map Grid.ofRows
private theorem box14881_0_gram15_right_eq : splitChild? row14881Orientation.signs box14881_0_gram15_run0 0 0 3 11 (-85397142811138) true = box14881_0_gram15_right := by decide +kernel

private def box14881_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram15_left.bind (run row14881Orientation.signs 32 0xb680b6408640643064a9b6959675637596a46084659296528652b0526052408194b084b092b082b09480648096b795b375b392b39783b08380735073b25375b853b886b787b3b093b98343b1))).map Grid.toRows)
private def box14881_0_gram16_run0 : Option (Grid 12) := box14881_0_gram16_run0Rows.map Grid.ofRows
private theorem box14881_0_gram16_run0_eq : (box14881_0_gram15_left.bind (run row14881Orientation.signs 32 0xb680b6408640643064a9b6959675637596a46084659296528652b0526052408194b084b092b082b09480648096b795b375b392b39783b08380735073b25375b853b886b787b3b093b98343b1)) = box14881_0_gram16_run0 := by decide +kernel

private def box14881_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram16_run0.bind (run row14881Orientation.signs 6 0xb680b6408640643064a9b695))).map Grid.toRows)
private def box14881_0_gram16_run32 : Option (Grid 12) := box14881_0_gram16_run32Rows.map Grid.ofRows
private theorem box14881_0_gram16_run32_eq : (box14881_0_gram16_run0.bind (run row14881Orientation.signs 6 0xb680b6408640643064a9b695)) = box14881_0_gram16_run32 := by decide +kernel

private theorem box14881_0_gram16_run : box14881_0_gram15_left.bind (run row14881Orientation.signs 38 0xb680b6408640643064a9b6959675637596a46084659296528652b0526052408194b084b092b082b09480648096b795b375b392b39783b08380735073b25375b853b886b787b3b093b98343b1) = box14881_0_gram16_run32 :=
  run_from_eq row14881Orientation.signs 32 6 0xb680b6408640643064a9b6959675637596a46084659296528652b0526052408194b084b092b082b09480648096b795b375b392b39783b08380735073b25375b853b886b787b3b093b98343b1 box14881_0_gram16_run0_eq (box14881_0_gram16_run32_eq)

def box14881_0_gram16 : Tree 12 := .close 38 0xb680b6408640643064a9b6959675637596a46084659296528652b0526052408194b084b092b082b09480648096b795b375b392b39783b08380735073b25375b853b886b787b3b093b98343b1
private theorem box14881_0_gram16_checked : box14881_0_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram16_run (by decide +kernel)

private def box14881_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram15_right.bind (run row14881Orientation.signs 29 0x9576967596a4653232b09480648064a986b796756375b6926592965292b096b7639795b397838073b25394b032b053b887b375b392b3b983b253))).map Grid.toRows)
private def box14881_0_gram17_run0 : Option (Grid 12) := box14881_0_gram17_run0Rows.map Grid.ofRows
private theorem box14881_0_gram17_run0_eq : (box14881_0_gram15_right.bind (run row14881Orientation.signs 29 0x9576967596a4653232b09480648064a986b796756375b6926592965292b096b7639795b397838073b25394b032b053b887b375b392b3b983b253)) = box14881_0_gram17_run0 := by decide +kernel

private theorem box14881_0_gram17_run : box14881_0_gram15_right.bind (run row14881Orientation.signs 29 0x9576967596a4653232b09480648064a986b796756375b6926592965292b096b7639795b397838073b25394b032b053b887b375b392b3b983b253) = box14881_0_gram17_run0 :=
  box14881_0_gram17_run0_eq

def box14881_0_gram17 : Tree 12 := .close 29 0x9576967596a4653232b09480648064a986b796756375b6926592965292b096b7639795b397838073b25394b032b053b887b375b392b3b983b253
private theorem box14881_0_gram17_checked : box14881_0_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram17_run (by decide +kernel)

def box14881_0_gram15 : Tree 12 := .split 1 0xb081 3 11 (-85397142811138) box14881_0_gram16 box14881_0_gram17
private theorem box14881_0_gram15_checked : box14881_0_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_0_gram15_run box14881_0_gram15_left_eq box14881_0_gram15_right_eq box14881_0_gram16_checked box14881_0_gram17_checked

private def box14881_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031))).map Grid.toRows)
private def box14881_0_gram18_run0 : Option (Grid 12) := box14881_0_gram18_run0Rows.map Grid.ofRows
private theorem box14881_0_gram18_run0_eq : (box14881_0_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031)) = box14881_0_gram18_run0 := by decide +kernel

private theorem box14881_0_gram18_run : box14881_0_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031) = box14881_0_gram18_run0 :=
  box14881_0_gram18_run0_eq

private def box14881_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram18_run0 0 0 3 11 (-85397142811138) false).map Grid.toRows)
private def box14881_0_gram18_left : Option (Grid 12) := box14881_0_gram18_leftRows.map Grid.ofRows
private theorem box14881_0_gram18_left_eq : splitChild? row14881Orientation.signs box14881_0_gram18_run0 0 0 3 11 (-85397142811138) false = box14881_0_gram18_left := by decide +kernel

private def box14881_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram18_run0 0 0 3 11 (-85397142811138) true).map Grid.toRows)
private def box14881_0_gram18_right : Option (Grid 12) := box14881_0_gram18_rightRows.map Grid.ofRows
private theorem box14881_0_gram18_right_eq : splitChild? row14881Orientation.signs box14881_0_gram18_run0 0 0 3 11 (-85397142811138) true = box14881_0_gram18_right := by decide +kernel

private def box14881_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram18_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_0_gram19_run0 : Option (Grid 12) := box14881_0_gram19_run0Rows.map Grid.ofRows
private theorem box14881_0_gram19_run0_eq : (box14881_0_gram18_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_0_gram19_run0 := by decide +kernel

private theorem box14881_0_gram19_run : box14881_0_gram18_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_0_gram19_run0 :=
  box14881_0_gram19_run0_eq

def box14881_0_gram19 : Tree 12 := .close 1 0xb031
private theorem box14881_0_gram19_checked : box14881_0_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram19_run (by decide +kernel)

private def box14881_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram18_right.bind (run row14881Orientation.signs 32 0x864242b164808640213064a942a932b896b786b782b592b382b3b253b692965292b032b032b896b782b595b39783b25394b042b032b053b887b392b3b983b253))).map Grid.toRows)
private def box14881_0_gram20_run0 : Option (Grid 12) := box14881_0_gram20_run0Rows.map Grid.ofRows
private theorem box14881_0_gram20_run0_eq : (box14881_0_gram18_right.bind (run row14881Orientation.signs 32 0x864242b164808640213064a942a932b896b786b782b592b382b3b253b692965292b032b032b896b782b595b39783b25394b042b032b053b887b392b3b983b253)) = box14881_0_gram20_run0 := by decide +kernel

private theorem box14881_0_gram20_run : box14881_0_gram18_right.bind (run row14881Orientation.signs 32 0x864242b164808640213064a942a932b896b786b782b592b382b3b253b692965292b032b032b896b782b595b39783b25394b042b032b053b887b392b3b983b253) = box14881_0_gram20_run0 :=
  box14881_0_gram20_run0_eq

def box14881_0_gram20 : Tree 12 := .close 32 0x864242b164808640213064a942a932b896b786b782b592b382b3b253b692965292b032b032b896b782b595b39783b25394b042b032b053b887b392b3b983b253
private theorem box14881_0_gram20_checked : box14881_0_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram20_run (by decide +kernel)

def box14881_0_gram18 : Tree 12 := .split 2 0xb041b031 3 11 (-85397142811138) box14881_0_gram19 box14881_0_gram20
private theorem box14881_0_gram18_checked : box14881_0_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram18_run box14881_0_gram18_left_eq box14881_0_gram18_right_eq box14881_0_gram19_checked box14881_0_gram20_checked

def box14881_0_gram14 : Tree 12 := .split 8 0xb0526052507353b8928595b3b093b983 1 11 (132286763583781) box14881_0_gram15 box14881_0_gram18
private theorem box14881_0_gram14_checked : box14881_0_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_0_gram14_run box14881_0_gram14_left_eq box14881_0_gram14_right_eq box14881_0_gram15_checked box14881_0_gram18_checked

private def box14881_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram13_right.bind (run row14881Orientation.signs 23 0x53b8b397b0979783b2533210605242b0218053b8b39782b587b397835073b25353b8b397928597b387b395b3b973))).map Grid.toRows)
private def box14881_0_gram21_run0 : Option (Grid 12) := box14881_0_gram21_run0Rows.map Grid.ofRows
private theorem box14881_0_gram21_run0_eq : (box14881_0_gram13_right.bind (run row14881Orientation.signs 23 0x53b8b397b0979783b2533210605242b0218053b8b39782b587b397835073b25353b8b397928597b387b395b3b973)) = box14881_0_gram21_run0 := by decide +kernel

private theorem box14881_0_gram21_run : box14881_0_gram13_right.bind (run row14881Orientation.signs 23 0x53b8b397b0979783b2533210605242b0218053b8b39782b587b397835073b25353b8b397928597b387b395b3b973) = box14881_0_gram21_run0 :=
  box14881_0_gram21_run0_eq

private def box14881_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram21_run0 0 0 1 11 (132286763583781) false).map Grid.toRows)
private def box14881_0_gram21_left : Option (Grid 12) := box14881_0_gram21_leftRows.map Grid.ofRows
private theorem box14881_0_gram21_left_eq : splitChild? row14881Orientation.signs box14881_0_gram21_run0 0 0 1 11 (132286763583781) false = box14881_0_gram21_left := by decide +kernel

private def box14881_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram21_run0 0 0 1 11 (132286763583781) true).map Grid.toRows)
private def box14881_0_gram21_right : Option (Grid 12) := box14881_0_gram21_rightRows.map Grid.ofRows
private theorem box14881_0_gram21_right_eq : splitChild? row14881Orientation.signs box14881_0_gram21_run0 0 0 1 11 (132286763583781) true = box14881_0_gram21_right := by decide +kernel

private def box14881_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram21_left.bind (run row14881Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box14881_0_gram22_run0 : Option (Grid 12) := box14881_0_gram22_run0Rows.map Grid.ofRows
private theorem box14881_0_gram22_run0_eq : (box14881_0_gram21_left.bind (run row14881Orientation.signs 1 0x32b0)) = box14881_0_gram22_run0 := by decide +kernel

private theorem box14881_0_gram22_run : box14881_0_gram21_left.bind (run row14881Orientation.signs 1 0x32b0) = box14881_0_gram22_run0 :=
  box14881_0_gram22_run0_eq

private def box14881_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram22_run0 0 0 3 11 (-61328891540695) false).map Grid.toRows)
private def box14881_0_gram22_left : Option (Grid 12) := box14881_0_gram22_leftRows.map Grid.ofRows
private theorem box14881_0_gram22_left_eq : splitChild? row14881Orientation.signs box14881_0_gram22_run0 0 0 3 11 (-61328891540695) false = box14881_0_gram22_left := by decide +kernel

private def box14881_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram22_run0 0 0 3 11 (-61328891540695) true).map Grid.toRows)
private def box14881_0_gram22_right : Option (Grid 12) := box14881_0_gram22_rightRows.map Grid.ofRows
private theorem box14881_0_gram22_right_eq : splitChild? row14881Orientation.signs box14881_0_gram22_run0 0 0 3 11 (-61328891540695) true = box14881_0_gram22_right := by decide +kernel

private def box14881_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram22_left.bind (run row14881Orientation.signs 32 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480618086b79675b253b69265926152b052605292b032b0218096b7b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253))).map Grid.toRows)
private def box14881_0_gram23_run0 : Option (Grid 12) := box14881_0_gram23_run0Rows.map Grid.ofRows
private theorem box14881_0_gram23_run0_eq : (box14881_0_gram22_left.bind (run row14881Orientation.signs 32 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480618086b79675b253b69265926152b052605292b032b0218096b7b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253)) = box14881_0_gram23_run0 := by decide +kernel

private def box14881_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram23_run0.bind (run row14881Orientation.signs 18 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480))).map Grid.toRows)
private def box14881_0_gram23_run32 : Option (Grid 12) := box14881_0_gram23_run32Rows.map Grid.ofRows
private theorem box14881_0_gram23_run32_eq : (box14881_0_gram23_run0.bind (run row14881Orientation.signs 18 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480)) = box14881_0_gram23_run32 := by decide +kernel

private theorem box14881_0_gram23_run : box14881_0_gram22_left.bind (run row14881Orientation.signs 50 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480618086b79675b253b69265926152b052605292b032b0218096b7b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253) = box14881_0_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 18 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480618086b79675b253b69265926152b052605292b032b0218096b7b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253 box14881_0_gram23_run0_eq (box14881_0_gram23_run32_eq)

def box14881_0_gram23 : Tree 12 := .close 50 0x64a996b794a69675b653653263756592648086b763b7967596a46592b67194b092b06480618086b79675b253b69265926152b052605292b032b0218096b7b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253
private theorem box14881_0_gram23_checked : box14881_0_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram23_run (by decide +kernel)

private def box14881_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973))).map Grid.toRows)
private def box14881_0_gram24_run0 : Option (Grid 12) := box14881_0_gram24_run0Rows.map Grid.ofRows
private theorem box14881_0_gram24_run0_eq : (box14881_0_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973)) = box14881_0_gram24_run0 := by decide +kernel

private theorem box14881_0_gram24_run : box14881_0_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973) = box14881_0_gram24_run0 :=
  box14881_0_gram24_run0_eq

def box14881_0_gram24 : Tree 12 := .close 5 0xb931b38787b391b3b973
private theorem box14881_0_gram24_checked : box14881_0_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram24_run (by decide +kernel)

def box14881_0_gram22 : Tree 12 := .split 1 0x32b0 3 11 (-61328891540695) box14881_0_gram23 box14881_0_gram24
private theorem box14881_0_gram22_checked : box14881_0_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box14881_0_gram22_run box14881_0_gram22_left_eq box14881_0_gram22_right_eq box14881_0_gram23_checked box14881_0_gram24_checked

private def box14881_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram21_right.bind (run row14881Orientation.signs 8 0xb25332b0b25332b0a1b4b253b04132b0))).map Grid.toRows)
private def box14881_0_gram25_run0 : Option (Grid 12) := box14881_0_gram25_run0Rows.map Grid.ofRows
private theorem box14881_0_gram25_run0_eq : (box14881_0_gram21_right.bind (run row14881Orientation.signs 8 0xb25332b0b25332b0a1b4b253b04132b0)) = box14881_0_gram25_run0 := by decide +kernel

private theorem box14881_0_gram25_run : box14881_0_gram21_right.bind (run row14881Orientation.signs 8 0xb25332b0b25332b0a1b4b253b04132b0) = box14881_0_gram25_run0 :=
  box14881_0_gram25_run0_eq

private def box14881_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram25_run0 0 0 3 11 (-61328891540695) false).map Grid.toRows)
private def box14881_0_gram25_left : Option (Grid 12) := box14881_0_gram25_leftRows.map Grid.ofRows
private theorem box14881_0_gram25_left_eq : splitChild? row14881Orientation.signs box14881_0_gram25_run0 0 0 3 11 (-61328891540695) false = box14881_0_gram25_left := by decide +kernel

private def box14881_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram25_run0 0 0 3 11 (-61328891540695) true).map Grid.toRows)
private def box14881_0_gram25_right : Option (Grid 12) := box14881_0_gram25_rightRows.map Grid.ofRows
private theorem box14881_0_gram25_right_eq : splitChild? row14881Orientation.signs box14881_0_gram25_run0 0 0 3 11 (-61328891540695) true = box14881_0_gram25_right := by decide +kernel

private def box14881_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram25_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a46532b6716480618086b763b7b671618086b7b69265926152605292b0218051b35073b253659294b032b053b896b782b587b395b375b392b3b093b983))).map Grid.toRows)
private def box14881_0_gram26_run0 : Option (Grid 12) := box14881_0_gram26_run0Rows.map Grid.ofRows
private theorem box14881_0_gram26_run0_eq : (box14881_0_gram25_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a46532b6716480618086b763b7b671618086b7b69265926152605292b0218051b35073b253659294b032b053b896b782b587b395b375b392b3b093b983)) = box14881_0_gram26_run0 := by decide +kernel

private def box14881_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram26_run0.bind (run row14881Orientation.signs 3 0x64a996b794a6))).map Grid.toRows)
private def box14881_0_gram26_run32 : Option (Grid 12) := box14881_0_gram26_run32Rows.map Grid.ofRows
private theorem box14881_0_gram26_run32_eq : (box14881_0_gram26_run0.bind (run row14881Orientation.signs 3 0x64a996b794a6)) = box14881_0_gram26_run32 := by decide +kernel

private theorem box14881_0_gram26_run : box14881_0_gram25_left.bind (run row14881Orientation.signs 35 0x64a996b794a6967596a46532b6716480618086b763b7b671618086b7b69265926152605292b0218051b35073b253659294b032b053b896b782b587b395b375b392b3b093b983) = box14881_0_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 3 0x64a996b794a6967596a46532b6716480618086b763b7b671618086b7b69265926152605292b0218051b35073b253659294b032b053b896b782b587b395b375b392b3b093b983 box14881_0_gram26_run0_eq (box14881_0_gram26_run32_eq)

def box14881_0_gram26 : Tree 12 := .close 35 0x64a996b794a6967596a46532b6716480618086b763b7b671618086b7b69265926152605292b0218051b35073b253659294b032b053b896b782b587b395b375b392b3b093b983
private theorem box14881_0_gram26_checked : box14881_0_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram26_run (by decide +kernel)

private def box14881_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram25_right.bind (run row14881Orientation.signs 32 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b2537253a59265929652605242b1a28194b092b032b064802180a8b995b875b853b8a598509896b786b753b7b697b097b38782b597b387b395b392b3b973b25332b0))).map Grid.toRows)
private def box14881_0_gram27_run0 : Option (Grid 12) := box14881_0_gram27_run0Rows.map Grid.ofRows
private theorem box14881_0_gram27_run0_eq : (box14881_0_gram25_right.bind (run row14881Orientation.signs 32 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b2537253a59265929652605242b1a28194b092b032b064802180a8b995b875b853b8a598509896b786b753b7b697b097b38782b597b387b395b392b3b973b25332b0)) = box14881_0_gram27_run0 := by decide +kernel

private def box14881_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram27_run0.bind (run row14881Orientation.signs 18 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b253))).map Grid.toRows)
private def box14881_0_gram27_run32 : Option (Grid 12) := box14881_0_gram27_run32Rows.map Grid.ofRows
private theorem box14881_0_gram27_run32_eq : (box14881_0_gram27_run0.bind (run row14881Orientation.signs 18 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b253)) = box14881_0_gram27_run32 := by decide +kernel

private theorem box14881_0_gram27_run : box14881_0_gram25_right.bind (run row14881Orientation.signs 50 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b2537253a59265929652605242b1a28194b092b032b064802180a8b995b875b853b8a598509896b786b753b7b697b097b38782b597b387b395b392b3b973b25332b0) = box14881_0_gram27_run32 :=
  run_from_eq row14881Orientation.signs 32 18 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b2537253a59265929652605242b1a28194b092b032b064802180a8b995b875b853b8a598509896b786b753b7b697b097b38782b597b387b395b392b3b973b25332b0 box14881_0_gram27_run0_eq (box14881_0_gram27_run32_eq)

def box14881_0_gram27 : Tree 12 := .close 50 0x604242b1b2412180642064a994a642a6a27682b5a795967596a4608495b397839573b2537253a59265929652605242b1a28194b092b032b064802180a8b995b875b853b8a598509896b786b753b7b697b097b38782b597b387b395b392b3b973b25332b0
private theorem box14881_0_gram27_checked : box14881_0_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram27_run (by decide +kernel)

def box14881_0_gram25 : Tree 12 := .split 8 0xb25332b0b25332b0a1b4b253b04132b0 3 11 (-61328891540695) box14881_0_gram26 box14881_0_gram27
private theorem box14881_0_gram25_checked : box14881_0_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram25_run box14881_0_gram25_left_eq box14881_0_gram25_right_eq box14881_0_gram26_checked box14881_0_gram27_checked

def box14881_0_gram21 : Tree 12 := .split 23 0x53b8b397b0979783b2533210605242b0218053b8b39782b587b397835073b25353b8b397928597b387b395b3b973 1 11 (132286763583781) box14881_0_gram22 box14881_0_gram25
private theorem box14881_0_gram21_checked : box14881_0_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram21_run box14881_0_gram21_left_eq box14881_0_gram21_right_eq box14881_0_gram22_checked box14881_0_gram25_checked

def box14881_0_gram13 : Tree 12 := .split 0 0x0 3 11 (-72191519238750) box14881_0_gram14 box14881_0_gram21
private theorem box14881_0_gram13_checked : box14881_0_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box14881_0_gram13_run box14881_0_gram13_left_eq box14881_0_gram13_right_eq box14881_0_gram14_checked box14881_0_gram21_checked

private def box14881_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram12_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_0_gram28_run0 : Option (Grid 12) := box14881_0_gram28_run0Rows.map Grid.ofRows
private theorem box14881_0_gram28_run0_eq : (box14881_0_gram12_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_0_gram28_run0 := by decide +kernel

private theorem box14881_0_gram28_run : box14881_0_gram12_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_0_gram28_run0 :=
  box14881_0_gram28_run0_eq

private def box14881_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram28_run0 0 0 3 11 (-73787093014192) false).map Grid.toRows)
private def box14881_0_gram28_left : Option (Grid 12) := box14881_0_gram28_leftRows.map Grid.ofRows
private theorem box14881_0_gram28_left_eq : splitChild? row14881Orientation.signs box14881_0_gram28_run0 0 0 3 11 (-73787093014192) false = box14881_0_gram28_left := by decide +kernel

private def box14881_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram28_run0 0 0 3 11 (-73787093014192) true).map Grid.toRows)
private def box14881_0_gram28_right : Option (Grid 12) := box14881_0_gram28_rightRows.map Grid.ofRows
private theorem box14881_0_gram28_right_eq : splitChild? row14881Orientation.signs box14881_0_gram28_run0 0 0 3 11 (-73787093014192) true = box14881_0_gram28_right := by decide +kernel

private def box14881_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram28_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_0_gram29_run0 : Option (Grid 12) := box14881_0_gram29_run0Rows.map Grid.ofRows
private theorem box14881_0_gram29_run0_eq : (box14881_0_gram28_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_0_gram29_run0 := by decide +kernel

private theorem box14881_0_gram29_run : box14881_0_gram28_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_0_gram29_run0 :=
  box14881_0_gram29_run0_eq

def box14881_0_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_0_gram29_checked : box14881_0_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram29_run (by decide +kernel)

private def box14881_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram28_right.bind (run row14881Orientation.signs 12 0x61206052218082b55073b25332b0b25353b8b397978387b3))).map Grid.toRows)
private def box14881_0_gram30_run0 : Option (Grid 12) := box14881_0_gram30_run0Rows.map Grid.ofRows
private theorem box14881_0_gram30_run0_eq : (box14881_0_gram28_right.bind (run row14881Orientation.signs 12 0x61206052218082b55073b25332b0b25353b8b397978387b3)) = box14881_0_gram30_run0 := by decide +kernel

private theorem box14881_0_gram30_run : box14881_0_gram28_right.bind (run row14881Orientation.signs 12 0x61206052218082b55073b25332b0b25353b8b397978387b3) = box14881_0_gram30_run0 :=
  box14881_0_gram30_run0_eq

private def box14881_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram30_run0 0 0 3 11 (-61901839394215) false).map Grid.toRows)
private def box14881_0_gram30_left : Option (Grid 12) := box14881_0_gram30_leftRows.map Grid.ofRows
private theorem box14881_0_gram30_left_eq : splitChild? row14881Orientation.signs box14881_0_gram30_run0 0 0 3 11 (-61901839394215) false = box14881_0_gram30_left := by decide +kernel

private def box14881_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_0_gram30_run0 0 0 3 11 (-61901839394215) true).map Grid.toRows)
private def box14881_0_gram30_right : Option (Grid 12) := box14881_0_gram30_rightRows.map Grid.ofRows
private theorem box14881_0_gram30_right_eq : splitChild? row14881Orientation.signs box14881_0_gram30_run0 0 0 3 11 (-61901839394215) true = box14881_0_gram30_right := by decide +kernel

private def box14881_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram30_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_0_gram31_run0 : Option (Grid 12) := box14881_0_gram31_run0Rows.map Grid.ofRows
private theorem box14881_0_gram31_run0_eq : (box14881_0_gram30_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_0_gram31_run0 := by decide +kernel

private theorem box14881_0_gram31_run : box14881_0_gram30_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_0_gram31_run0 :=
  box14881_0_gram31_run0_eq

def box14881_0_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_0_gram31_checked : box14881_0_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box14881_0_gram31_run (by decide +kernel)

private def box14881_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_0_gram30_right.bind (run row14881Orientation.signs 24 0x864064a996b786b796a4807360524081b67194b064806180509886b7b697b09797b387b395b381b371b370b3b193b973))).map Grid.toRows)
private def box14881_0_gram32_run0 : Option (Grid 12) := box14881_0_gram32_run0Rows.map Grid.ofRows
private theorem box14881_0_gram32_run0_eq : (box14881_0_gram30_right.bind (run row14881Orientation.signs 24 0x864064a996b786b796a4807360524081b67194b064806180509886b7b697b09797b387b395b381b371b370b3b193b973)) = box14881_0_gram32_run0 := by decide +kernel

private theorem box14881_0_gram32_run : box14881_0_gram30_right.bind (run row14881Orientation.signs 24 0x864064a996b786b796a4807360524081b67194b064806180509886b7b697b09797b387b395b381b371b370b3b193b973) = box14881_0_gram32_run0 :=
  box14881_0_gram32_run0_eq

def box14881_0_gram32 : Tree 12 := .close 24 0x864064a996b786b796a4807360524081b67194b064806180509886b7b697b09797b387b395b381b371b370b3b193b973
private theorem box14881_0_gram32_checked : box14881_0_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box14881_0_gram32_run (by decide +kernel)

def box14881_0_gram30 : Tree 12 := .split 12 0x61206052218082b55073b25332b0b25353b8b397978387b3 3 11 (-61901839394215) box14881_0_gram31 box14881_0_gram32
private theorem box14881_0_gram30_checked : box14881_0_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram30_run box14881_0_gram30_left_eq box14881_0_gram30_right_eq box14881_0_gram31_checked box14881_0_gram32_checked

def box14881_0_gram28 : Tree 12 := .split 1 0xb041 3 11 (-73787093014192) box14881_0_gram29 box14881_0_gram30
private theorem box14881_0_gram28_checked : box14881_0_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram28_run box14881_0_gram28_left_eq box14881_0_gram28_right_eq box14881_0_gram29_checked box14881_0_gram30_checked

def box14881_0_gram12 : Tree 12 := .split 0 0x0 1 11 (149450105650245) box14881_0_gram13 box14881_0_gram28
private theorem box14881_0_gram12_checked : box14881_0_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram12_run box14881_0_gram12_left_eq box14881_0_gram12_right_eq box14881_0_gram13_checked box14881_0_gram28_checked

def box14881_0_gram10 : Tree 12 := .split 0 0x0 3 11 (-98602766383525) box14881_0_gram11 box14881_0_gram12
private theorem box14881_0_gram10_checked : box14881_0_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_0_gram10_run box14881_0_gram10_left_eq box14881_0_gram10_right_eq box14881_0_gram11_checked box14881_0_gram12_checked

def box14881_0_gram0 : Tree 12 := .split 20 0xb285321082b521303210b2852130321021303210b34021303210b09782b55183b081408121303210 1 11 (115123421517317) box14881_0_gram1 box14881_0_gram10
private theorem box14881_0_gram0_checked : box14881_0_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_0_start = true :=
  Tree.checkToFrom_split_eq box14881_0_gram0_run box14881_0_gram0_left_eq box14881_0_gram0_right_eq box14881_0_gram1_checked box14881_0_gram10_checked

def box14881_0 : CoherenceTree 12 := .box box14881_0_gram0

theorem box14881_0_checked : box14881_0.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box14881_0_gram0)
    box14881_0_start_eq box14881_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
