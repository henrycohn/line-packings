module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27141_4_start : Option (Grid 12) := box27141_4_startRows.map Grid.ofRows
private theorem box27141_4_start_eq : (some (angleStart row27141Pattern row27141Cuts (205265626766245, 205635062673177))) = box27141_4_start := by decide +kernel

private def box27141_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_start.bind (run row27141Orientation.signs 14 0x21303210213032102130321054a3a04376a298b1b041904121303210))).map Grid.toRows)
private def box27141_4_gram0_run0 : Option (Grid 12) := box27141_4_gram0_run0Rows.map Grid.ofRows
private theorem box27141_4_gram0_run0_eq : (box27141_4_start.bind (run row27141Orientation.signs 14 0x21303210213032102130321054a3a04376a298b1b041904121303210)) = box27141_4_gram0_run0 := by decide +kernel

private theorem box27141_4_gram0_run : box27141_4_start.bind (run row27141Orientation.signs 14 0x21303210213032102130321054a3a04376a298b1b041904121303210) = box27141_4_gram0_run0 :=
  box27141_4_gram0_run0_eq

private def box27141_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram0_run0 0 0 1 6 (114066519206825) false).map Grid.toRows)
private def box27141_4_gram0_left : Option (Grid 12) := box27141_4_gram0_leftRows.map Grid.ofRows
private theorem box27141_4_gram0_left_eq : splitChild? row27141Orientation.signs box27141_4_gram0_run0 0 0 1 6 (114066519206825) false = box27141_4_gram0_left := by decide +kernel

private def box27141_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram0_run0 0 0 1 6 (114066519206825) true).map Grid.toRows)
private def box27141_4_gram0_right : Option (Grid 12) := box27141_4_gram0_rightRows.map Grid.ofRows
private theorem box27141_4_gram0_right_eq : splitChild? row27141Orientation.signs box27141_4_gram0_run0 0 0 1 6 (114066519206825) true = box27141_4_gram0_right := by decide +kernel

private def box27141_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351))).map Grid.toRows)
private def box27141_4_gram1_run0 : Option (Grid 12) := box27141_4_gram1_run0Rows.map Grid.ofRows
private theorem box27141_4_gram1_run0_eq : (box27141_4_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351)) = box27141_4_gram1_run0 := by decide +kernel

private theorem box27141_4_gram1_run : box27141_4_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351) = box27141_4_gram1_run0 :=
  box27141_4_gram1_run0_eq

private def box27141_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram1_run0 0 0 4 6 (-77689272784038) false).map Grid.toRows)
private def box27141_4_gram1_left : Option (Grid 12) := box27141_4_gram1_leftRows.map Grid.ofRows
private theorem box27141_4_gram1_left_eq : splitChild? row27141Orientation.signs box27141_4_gram1_run0 0 0 4 6 (-77689272784038) false = box27141_4_gram1_left := by decide +kernel

private def box27141_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram1_run0 0 0 4 6 (-77689272784038) true).map Grid.toRows)
private def box27141_4_gram1_right : Option (Grid 12) := box27141_4_gram1_rightRows.map Grid.ofRows
private theorem box27141_4_gram1_right_eq : splitChild? row27141Orientation.signs box27141_4_gram1_run0 0 0 4 6 (-77689272784038) true = box27141_4_gram1_right := by decide +kernel

private def box27141_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram1_left.bind (run row27141Orientation.signs 21 0x639464a993a4a96464a9a964546364a96394a96464a993a4a96464a9a964865364a963a4a694a964b654))).map Grid.toRows)
private def box27141_4_gram2_run0 : Option (Grid 12) := box27141_4_gram2_run0Rows.map Grid.ofRows
private theorem box27141_4_gram2_run0_eq : (box27141_4_gram1_left.bind (run row27141Orientation.signs 21 0x639464a993a4a96464a9a964546364a96394a96464a993a4a96464a9a964865364a963a4a694a964b654)) = box27141_4_gram2_run0 := by decide +kernel

private theorem box27141_4_gram2_run : box27141_4_gram1_left.bind (run row27141Orientation.signs 21 0x639464a993a4a96464a9a964546364a96394a96464a993a4a96464a9a964865364a963a4a694a964b654) = box27141_4_gram2_run0 :=
  box27141_4_gram2_run0_eq

private def box27141_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram2_run0 0 0 1 6 (68282247473649) false).map Grid.toRows)
private def box27141_4_gram2_left : Option (Grid 12) := box27141_4_gram2_leftRows.map Grid.ofRows
private theorem box27141_4_gram2_left_eq : splitChild? row27141Orientation.signs box27141_4_gram2_run0 0 0 1 6 (68282247473649) false = box27141_4_gram2_left := by decide +kernel

private def box27141_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram2_run0 0 0 1 6 (68282247473649) true).map Grid.toRows)
private def box27141_4_gram2_right : Option (Grid 12) := box27141_4_gram2_rightRows.map Grid.ofRows
private theorem box27141_4_gram2_right_eq : splitChild? row27141Orientation.signs box27141_4_gram2_run0 0 0 1 6 (68282247473649) true = box27141_4_gram2_right := by decide +kernel

private def box27141_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_4_gram3_run0 : Option (Grid 12) := box27141_4_gram3_run0Rows.map Grid.ofRows
private theorem box27141_4_gram3_run0_eq : (box27141_4_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_4_gram3_run0 := by decide +kernel

private theorem box27141_4_gram3_run : box27141_4_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_4_gram3_run0 :=
  box27141_4_gram3_run0_eq

def box27141_4_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_4_gram3_checked : box27141_4_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram3_run (by decide +kernel)

private def box27141_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram2_right.bind (run row27141Orientation.signs 32 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a692a3a263a163865363a2a062a8618261854132a0a28784a68653a062a86182618541a28784a68653a8618261854184a68691a86186b1a04186b9a163b6916031))).map Grid.toRows)
private def box27141_4_gram4_run0 : Option (Grid 12) := box27141_4_gram4_run0Rows.map Grid.ofRows
private theorem box27141_4_gram4_run0_eq : (box27141_4_gram2_right.bind (run row27141Orientation.signs 32 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a692a3a263a163865363a2a062a8618261854132a0a28784a68653a062a86182618541a28784a68653a8618261854184a68691a86186b1a04186b9a163b6916031)) = box27141_4_gram4_run0 := by decide +kernel

private def box27141_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram4_run0.bind (run row27141Orientation.signs 19 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a6))).map Grid.toRows)
private def box27141_4_gram4_run32 : Option (Grid 12) := box27141_4_gram4_run32Rows.map Grid.ofRows
private theorem box27141_4_gram4_run32_eq : (box27141_4_gram4_run0.bind (run row27141Orientation.signs 19 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a6)) = box27141_4_gram4_run32 := by decide +kernel

private theorem box27141_4_gram4_run : box27141_4_gram2_right.bind (run row27141Orientation.signs 51 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a692a3a263a163865363a2a062a8618261854132a0a28784a68653a062a86182618541a28784a68653a8618261854184a68691a86186b1a04186b9a163b6916031) = box27141_4_gram4_run32 :=
  run_from_eq row27141Orientation.signs 32 19 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a692a3a263a163865363a2a062a8618261854132a0a28784a68653a062a86182618541a28784a68653a8618261854184a68691a86186b1a04186b9a163b6916031 box27141_4_gram4_run0_eq (box27141_4_gram4_run32_eq)

def box27141_4_gram4 : Tree 12 := .close 51 0x4096609490a260a2a0629062603192a0a2876394a2639062a861826132a02130a28793a692a692a3a263a163865363a2a062a8618261854132a0a28784a68653a062a86182618541a28784a68653a8618261854184a68691a86186b1a04186b9a163b6916031
private theorem box27141_4_gram4_checked : box27141_4_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram4_run (by decide +kernel)

def box27141_4_gram2 : Tree 12 := .split 21 0x639464a993a4a96464a9a964546364a96394a96464a993a4a96464a9a964865364a963a4a694a964b654 1 6 (68282247473649) box27141_4_gram3 box27141_4_gram4
private theorem box27141_4_gram2_checked : box27141_4_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram2_run box27141_4_gram2_left_eq box27141_4_gram2_right_eq box27141_4_gram3_checked box27141_4_gram4_checked

private theorem box27141_4_gram5_run : box27141_4_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_4_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_4_gram1_right

private def box27141_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram1_right 0 0 1 6 (68282247473649) false).map Grid.toRows)
private def box27141_4_gram5_left : Option (Grid 12) := box27141_4_gram5_leftRows.map Grid.ofRows
private theorem box27141_4_gram5_left_eq : splitChild? row27141Orientation.signs box27141_4_gram1_right 0 0 1 6 (68282247473649) false = box27141_4_gram5_left := by decide +kernel

private def box27141_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram1_right 0 0 1 6 (68282247473649) true).map Grid.toRows)
private def box27141_4_gram5_right : Option (Grid 12) := box27141_4_gram5_rightRows.map Grid.ofRows
private theorem box27141_4_gram5_right_eq : splitChild? row27141Orientation.signs box27141_4_gram1_right 0 0 1 6 (68282247473649) true = box27141_4_gram5_right := by decide +kernel

private def box27141_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram5_left.bind (run row27141Orientation.signs 2 0xb165b691))).map Grid.toRows)
private def box27141_4_gram6_run0 : Option (Grid 12) := box27141_4_gram6_run0Rows.map Grid.ofRows
private theorem box27141_4_gram6_run0_eq : (box27141_4_gram5_left.bind (run row27141Orientation.signs 2 0xb165b691)) = box27141_4_gram6_run0 := by decide +kernel

private theorem box27141_4_gram6_run : box27141_4_gram5_left.bind (run row27141Orientation.signs 2 0xb165b691) = box27141_4_gram6_run0 :=
  box27141_4_gram6_run0_eq

def box27141_4_gram6 : Tree 12 := .close 2 0xb165b691
private theorem box27141_4_gram6_checked : box27141_4_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram6_run (by decide +kernel)

private def box27141_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram5_right.bind (run row27141Orientation.signs 6 0x6381869186b186b9b691b651))).map Grid.toRows)
private def box27141_4_gram7_run0 : Option (Grid 12) := box27141_4_gram7_run0Rows.map Grid.ofRows
private theorem box27141_4_gram7_run0_eq : (box27141_4_gram5_right.bind (run row27141Orientation.signs 6 0x6381869186b186b9b691b651)) = box27141_4_gram7_run0 := by decide +kernel

private theorem box27141_4_gram7_run : box27141_4_gram5_right.bind (run row27141Orientation.signs 6 0x6381869186b186b9b691b651) = box27141_4_gram7_run0 :=
  box27141_4_gram7_run0_eq

private def box27141_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram7_run0 0 0 4 6 (-47797106355974) false).map Grid.toRows)
private def box27141_4_gram7_left : Option (Grid 12) := box27141_4_gram7_leftRows.map Grid.ofRows
private theorem box27141_4_gram7_left_eq : splitChild? row27141Orientation.signs box27141_4_gram7_run0 0 0 4 6 (-47797106355974) false = box27141_4_gram7_left := by decide +kernel

private def box27141_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram7_run0 0 0 4 6 (-47797106355974) true).map Grid.toRows)
private def box27141_4_gram7_right : Option (Grid 12) := box27141_4_gram7_rightRows.map Grid.ofRows
private theorem box27141_4_gram7_right_eq : splitChild? row27141Orientation.signs box27141_4_gram7_run0 0 0 4 6 (-47797106355974) true = box27141_4_gram7_right := by decide +kernel

private def box27141_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram7_left.bind (run row27141Orientation.signs 6 0x60316394a19693a4a194a964))).map Grid.toRows)
private def box27141_4_gram8_run0 : Option (Grid 12) := box27141_4_gram8_run0Rows.map Grid.ofRows
private theorem box27141_4_gram8_run0_eq : (box27141_4_gram7_left.bind (run row27141Orientation.signs 6 0x60316394a19693a4a194a964)) = box27141_4_gram8_run0 := by decide +kernel

private theorem box27141_4_gram8_run : box27141_4_gram7_left.bind (run row27141Orientation.signs 6 0x60316394a19693a4a194a964) = box27141_4_gram8_run0 :=
  box27141_4_gram8_run0_eq

private def box27141_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram8_run0 0 0 1 6 (91174383340237) false).map Grid.toRows)
private def box27141_4_gram8_left : Option (Grid 12) := box27141_4_gram8_leftRows.map Grid.ofRows
private theorem box27141_4_gram8_left_eq : splitChild? row27141Orientation.signs box27141_4_gram8_run0 0 0 1 6 (91174383340237) false = box27141_4_gram8_left := by decide +kernel

private def box27141_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram8_run0 0 0 1 6 (91174383340237) true).map Grid.toRows)
private def box27141_4_gram8_right : Option (Grid 12) := box27141_4_gram8_rightRows.map Grid.ofRows
private theorem box27141_4_gram8_right_eq : splitChild? row27141Orientation.signs box27141_4_gram8_run0 0 0 1 6 (91174383340237) true = box27141_4_gram8_right := by decide +kernel

private def box27141_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram8_left.bind (run row27141Orientation.signs 2 0x63416310))).map Grid.toRows)
private def box27141_4_gram9_run0 : Option (Grid 12) := box27141_4_gram9_run0Rows.map Grid.ofRows
private theorem box27141_4_gram9_run0_eq : (box27141_4_gram8_left.bind (run row27141Orientation.signs 2 0x63416310)) = box27141_4_gram9_run0 := by decide +kernel

private theorem box27141_4_gram9_run : box27141_4_gram8_left.bind (run row27141Orientation.signs 2 0x63416310) = box27141_4_gram9_run0 :=
  box27141_4_gram9_run0_eq

def box27141_4_gram9 : Tree 12 := .close 2 0x63416310
private theorem box27141_4_gram9_checked : box27141_4_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram9_run (by decide +kernel)

private def box27141_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram8_right.bind (run row27141Orientation.signs 13 0x8164846381638653614386b1b69163416310b1a5a164ba616031))).map Grid.toRows)
private def box27141_4_gram10_run0 : Option (Grid 12) := box27141_4_gram10_run0Rows.map Grid.ofRows
private theorem box27141_4_gram10_run0_eq : (box27141_4_gram8_right.bind (run row27141Orientation.signs 13 0x8164846381638653614386b1b69163416310b1a5a164ba616031)) = box27141_4_gram10_run0 := by decide +kernel

private theorem box27141_4_gram10_run : box27141_4_gram8_right.bind (run row27141Orientation.signs 13 0x8164846381638653614386b1b69163416310b1a5a164ba616031) = box27141_4_gram10_run0 :=
  box27141_4_gram10_run0_eq

def box27141_4_gram10 : Tree 12 := .close 13 0x8164846381638653614386b1b69163416310b1a5a164ba616031
private theorem box27141_4_gram10_checked : box27141_4_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram10_run (by decide +kernel)

def box27141_4_gram8 : Tree 12 := .split 6 0x60316394a19693a4a194a964 1 6 (91174383340237) box27141_4_gram9 box27141_4_gram10
private theorem box27141_4_gram8_checked : box27141_4_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram8_run box27141_4_gram8_left_eq box27141_4_gram8_right_eq box27141_4_gram9_checked box27141_4_gram10_checked

private def box27141_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram7_right.bind (run row27141Orientation.signs 12 0x8163614364b1b6a186a1b4a163a1ba61ba41a864a164b461))).map Grid.toRows)
private def box27141_4_gram11_run0 : Option (Grid 12) := box27141_4_gram11_run0Rows.map Grid.ofRows
private theorem box27141_4_gram11_run0_eq : (box27141_4_gram7_right.bind (run row27141Orientation.signs 12 0x8163614364b1b6a186a1b4a163a1ba61ba41a864a164b461)) = box27141_4_gram11_run0 := by decide +kernel

private theorem box27141_4_gram11_run : box27141_4_gram7_right.bind (run row27141Orientation.signs 12 0x8163614364b1b6a186a1b4a163a1ba61ba41a864a164b461) = box27141_4_gram11_run0 :=
  box27141_4_gram11_run0_eq

def box27141_4_gram11 : Tree 12 := .close 12 0x8163614364b1b6a186a1b4a163a1ba61ba41a864a164b461
private theorem box27141_4_gram11_checked : box27141_4_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram11_run (by decide +kernel)

def box27141_4_gram7 : Tree 12 := .split 6 0x6381869186b186b9b691b651 4 6 (-47797106355974) box27141_4_gram8 box27141_4_gram11
private theorem box27141_4_gram7_checked : box27141_4_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram7_run box27141_4_gram7_left_eq box27141_4_gram7_right_eq box27141_4_gram8_checked box27141_4_gram11_checked

def box27141_4_gram5 : Tree 12 := .split 0 0x0 1 6 (68282247473649) box27141_4_gram6 box27141_4_gram7
private theorem box27141_4_gram5_checked : box27141_4_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram5_run box27141_4_gram5_left_eq box27141_4_gram5_right_eq box27141_4_gram6_checked box27141_4_gram7_checked

def box27141_4_gram1 : Tree 12 := .split 2 0xa1656351 4 6 (-77689272784038) box27141_4_gram2 box27141_4_gram5
private theorem box27141_4_gram1_checked : box27141_4_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram1_run box27141_4_gram1_left_eq box27141_4_gram1_right_eq box27141_4_gram2_checked box27141_4_gram5_checked

private def box27141_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram0_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_4_gram12_run0 : Option (Grid 12) := box27141_4_gram12_run0Rows.map Grid.ofRows
private theorem box27141_4_gram12_run0_eq : (box27141_4_gram0_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_4_gram12_run0 := by decide +kernel

private theorem box27141_4_gram12_run : box27141_4_gram0_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_4_gram12_run0 :=
  box27141_4_gram12_run0_eq

private def box27141_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram12_run0 0 0 4 6 (-77689272784038) false).map Grid.toRows)
private def box27141_4_gram12_left : Option (Grid 12) := box27141_4_gram12_leftRows.map Grid.ofRows
private theorem box27141_4_gram12_left_eq : splitChild? row27141Orientation.signs box27141_4_gram12_run0 0 0 4 6 (-77689272784038) false = box27141_4_gram12_left := by decide +kernel

private def box27141_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram12_run0 0 0 4 6 (-77689272784038) true).map Grid.toRows)
private def box27141_4_gram12_right : Option (Grid 12) := box27141_4_gram12_rightRows.map Grid.ofRows
private theorem box27141_4_gram12_right_eq : splitChild? row27141Orientation.signs box27141_4_gram12_run0 0 0 4 6 (-77689272784038) true = box27141_4_gram12_right := by decide +kernel

private def box27141_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram12_left.bind (run row27141Orientation.signs 3 0x63a4a1646041))).map Grid.toRows)
private def box27141_4_gram13_run0 : Option (Grid 12) := box27141_4_gram13_run0Rows.map Grid.ofRows
private theorem box27141_4_gram13_run0_eq : (box27141_4_gram12_left.bind (run row27141Orientation.signs 3 0x63a4a1646041)) = box27141_4_gram13_run0 := by decide +kernel

private theorem box27141_4_gram13_run : box27141_4_gram12_left.bind (run row27141Orientation.signs 3 0x63a4a1646041) = box27141_4_gram13_run0 :=
  box27141_4_gram13_run0_eq

private def box27141_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram13_run0 0 0 4 6 (-106042095558554) false).map Grid.toRows)
private def box27141_4_gram13_left : Option (Grid 12) := box27141_4_gram13_leftRows.map Grid.ofRows
private theorem box27141_4_gram13_left_eq : splitChild? row27141Orientation.signs box27141_4_gram13_run0 0 0 4 6 (-106042095558554) false = box27141_4_gram13_left := by decide +kernel

private def box27141_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram13_run0 0 0 4 6 (-106042095558554) true).map Grid.toRows)
private def box27141_4_gram13_right : Option (Grid 12) := box27141_4_gram13_rightRows.map Grid.ofRows
private theorem box27141_4_gram13_right_eq : splitChild? row27141Orientation.signs box27141_4_gram13_run0 0 0 4 6 (-106042095558554) true = box27141_4_gram13_right := by decide +kernel

private def box27141_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram13_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_4_gram14_run0 : Option (Grid 12) := box27141_4_gram14_run0Rows.map Grid.ofRows
private theorem box27141_4_gram14_run0_eq : (box27141_4_gram13_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_4_gram14_run0 := by decide +kernel

private theorem box27141_4_gram14_run : box27141_4_gram13_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_4_gram14_run0 :=
  box27141_4_gram14_run0_eq

def box27141_4_gram14 : Tree 12 := .close 1 0x6041
private theorem box27141_4_gram14_checked : box27141_4_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram14_run (by decide +kernel)

private def box27141_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram13_right.bind (run row27141Orientation.signs 17 0x869484638694846386948463869484638631614384a6869463948493a89193a4a964))).map Grid.toRows)
private def box27141_4_gram15_run0 : Option (Grid 12) := box27141_4_gram15_run0Rows.map Grid.ofRows
private theorem box27141_4_gram15_run0_eq : (box27141_4_gram13_right.bind (run row27141Orientation.signs 17 0x869484638694846386948463869484638631614384a6869463948493a89193a4a964)) = box27141_4_gram15_run0 := by decide +kernel

private theorem box27141_4_gram15_run : box27141_4_gram13_right.bind (run row27141Orientation.signs 17 0x869484638694846386948463869484638631614384a6869463948493a89193a4a964) = box27141_4_gram15_run0 :=
  box27141_4_gram15_run0_eq

private def box27141_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram15_run0 0 0 1 6 (141195907341226) false).map Grid.toRows)
private def box27141_4_gram15_left : Option (Grid 12) := box27141_4_gram15_leftRows.map Grid.ofRows
private theorem box27141_4_gram15_left_eq : splitChild? row27141Orientation.signs box27141_4_gram15_run0 0 0 1 6 (141195907341226) false = box27141_4_gram15_left := by decide +kernel

private def box27141_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram15_run0 0 0 1 6 (141195907341226) true).map Grid.toRows)
private def box27141_4_gram15_right : Option (Grid 12) := box27141_4_gram15_rightRows.map Grid.ofRows
private theorem box27141_4_gram15_right_eq : splitChild? row27141Orientation.signs box27141_4_gram15_run0 0 0 1 6 (141195907341226) true = box27141_4_gram15_right := by decide +kernel

private def box27141_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram15_left.bind (run row27141Orientation.signs 4 0xa062a28782618631))).map Grid.toRows)
private def box27141_4_gram16_run0 : Option (Grid 12) := box27141_4_gram16_run0Rows.map Grid.ofRows
private theorem box27141_4_gram16_run0_eq : (box27141_4_gram15_left.bind (run row27141Orientation.signs 4 0xa062a28782618631)) = box27141_4_gram16_run0 := by decide +kernel

private theorem box27141_4_gram16_run : box27141_4_gram15_left.bind (run row27141Orientation.signs 4 0xa062a28782618631) = box27141_4_gram16_run0 :=
  box27141_4_gram16_run0_eq

def box27141_4_gram16 : Tree 12 := .close 4 0xa062a28782618631
private theorem box27141_4_gram16_checked : box27141_4_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram16_run (by decide +kernel)

private def box27141_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram15_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_4_gram17_run0 : Option (Grid 12) := box27141_4_gram17_run0Rows.map Grid.ofRows
private theorem box27141_4_gram17_run0_eq : (box27141_4_gram15_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_4_gram17_run0 := by decide +kernel

private theorem box27141_4_gram17_run : box27141_4_gram15_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_4_gram17_run0 :=
  box27141_4_gram17_run0_eq

def box27141_4_gram17 : Tree 12 := .close 1 0x6041
private theorem box27141_4_gram17_checked : box27141_4_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram17_run (by decide +kernel)

def box27141_4_gram15 : Tree 12 := .split 17 0x869484638694846386948463869484638631614384a6869463948493a89193a4a964 1 6 (141195907341226) box27141_4_gram16 box27141_4_gram17
private theorem box27141_4_gram15_checked : box27141_4_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram15_run box27141_4_gram15_left_eq box27141_4_gram15_right_eq box27141_4_gram16_checked box27141_4_gram17_checked

def box27141_4_gram13 : Tree 12 := .split 3 0x63a4a1646041 4 6 (-106042095558554) box27141_4_gram14 box27141_4_gram15
private theorem box27141_4_gram13_checked : box27141_4_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram13_run box27141_4_gram13_left_eq box27141_4_gram13_right_eq box27141_4_gram14_checked box27141_4_gram15_checked

private theorem box27141_4_gram18_run : box27141_4_gram12_right.bind (run row27141Orientation.signs 0 0x0) = box27141_4_gram12_right :=
  run_from_zero row27141Orientation.signs 0 box27141_4_gram12_right

private def box27141_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram12_right 0 0 1 6 (159850790940001) false).map Grid.toRows)
private def box27141_4_gram18_left : Option (Grid 12) := box27141_4_gram18_leftRows.map Grid.ofRows
private theorem box27141_4_gram18_left_eq : splitChild? row27141Orientation.signs box27141_4_gram12_right 0 0 1 6 (159850790940001) false = box27141_4_gram18_left := by decide +kernel

private def box27141_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram12_right 0 0 1 6 (159850790940001) true).map Grid.toRows)
private def box27141_4_gram18_right : Option (Grid 12) := box27141_4_gram18_rightRows.map Grid.ofRows
private theorem box27141_4_gram18_right_eq : splitChild? row27141Orientation.signs box27141_4_gram12_right 0 0 1 6 (159850790940001) true = box27141_4_gram18_right := by decide +kernel

private theorem box27141_4_gram19_run : box27141_4_gram18_left.bind (run row27141Orientation.signs 0 0x0) = box27141_4_gram18_left :=
  run_from_zero row27141Orientation.signs 0 box27141_4_gram18_left

private def box27141_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram18_left 0 0 4 6 (-47797106355974) false).map Grid.toRows)
private def box27141_4_gram19_left : Option (Grid 12) := box27141_4_gram19_leftRows.map Grid.ofRows
private theorem box27141_4_gram19_left_eq : splitChild? row27141Orientation.signs box27141_4_gram18_left 0 0 4 6 (-47797106355974) false = box27141_4_gram19_left := by decide +kernel

private def box27141_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram18_left 0 0 4 6 (-47797106355974) true).map Grid.toRows)
private def box27141_4_gram19_right : Option (Grid 12) := box27141_4_gram19_rightRows.map Grid.ofRows
private theorem box27141_4_gram19_right_eq : splitChild? row27141Orientation.signs box27141_4_gram18_left 0 0 4 6 (-47797106355974) true = box27141_4_gram19_right := by decide +kernel

private def box27141_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram19_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_4_gram20_run0 : Option (Grid 12) := box27141_4_gram20_run0Rows.map Grid.ofRows
private theorem box27141_4_gram20_run0_eq : (box27141_4_gram19_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_4_gram20_run0 := by decide +kernel

private theorem box27141_4_gram20_run : box27141_4_gram19_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_4_gram20_run0 :=
  box27141_4_gram20_run0_eq

private def box27141_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram20_run0 0 0 1 6 (136958655073413) false).map Grid.toRows)
private def box27141_4_gram20_left : Option (Grid 12) := box27141_4_gram20_leftRows.map Grid.ofRows
private theorem box27141_4_gram20_left_eq : splitChild? row27141Orientation.signs box27141_4_gram20_run0 0 0 1 6 (136958655073413) false = box27141_4_gram20_left := by decide +kernel

private def box27141_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram20_run0 0 0 1 6 (136958655073413) true).map Grid.toRows)
private def box27141_4_gram20_right : Option (Grid 12) := box27141_4_gram20_rightRows.map Grid.ofRows
private theorem box27141_4_gram20_right_eq : splitChild? row27141Orientation.signs box27141_4_gram20_run0 0 0 1 6 (136958655073413) true = box27141_4_gram20_right := by decide +kernel

private def box27141_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram20_left.bind (run row27141Orientation.signs 3 0x504154615061))).map Grid.toRows)
private def box27141_4_gram21_run0 : Option (Grid 12) := box27141_4_gram21_run0Rows.map Grid.ofRows
private theorem box27141_4_gram21_run0_eq : (box27141_4_gram20_left.bind (run row27141Orientation.signs 3 0x504154615061)) = box27141_4_gram21_run0 := by decide +kernel

private theorem box27141_4_gram21_run : box27141_4_gram20_left.bind (run row27141Orientation.signs 3 0x504154615061) = box27141_4_gram21_run0 :=
  box27141_4_gram21_run0_eq

private def box27141_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram21_run0 0 0 4 6 (-62743189570006) false).map Grid.toRows)
private def box27141_4_gram21_left : Option (Grid 12) := box27141_4_gram21_leftRows.map Grid.ofRows
private theorem box27141_4_gram21_left_eq : splitChild? row27141Orientation.signs box27141_4_gram21_run0 0 0 4 6 (-62743189570006) false = box27141_4_gram21_left := by decide +kernel

private def box27141_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram21_run0 0 0 4 6 (-62743189570006) true).map Grid.toRows)
private def box27141_4_gram21_right : Option (Grid 12) := box27141_4_gram21_rightRows.map Grid.ofRows
private theorem box27141_4_gram21_right_eq : splitChild? row27141Orientation.signs box27141_4_gram21_run0 0 0 4 6 (-62743189570006) true = box27141_4_gram21_right := by decide +kernel

private def box27141_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram21_left.bind (run row27141Orientation.signs 32 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a28786948094a064a8918261863184909840634084308694a19480946094a96490648463a65390438631634084a68694a36493648493a891603193a463a46394a964))).map Grid.toRows)
private def box27141_4_gram22_run0 : Option (Grid 12) := box27141_4_gram22_run0Rows.map Grid.ofRows
private theorem box27141_4_gram22_run0_eq : (box27141_4_gram21_left.bind (run row27141Orientation.signs 32 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a28786948094a064a8918261863184909840634084308694a19480946094a96490648463a65390438631634084a68694a36493648493a891603193a463a46394a964)) = box27141_4_gram22_run0 := by decide +kernel

private def box27141_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram22_run0.bind (run row27141Orientation.signs 18 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a287))).map Grid.toRows)
private def box27141_4_gram22_run32 : Option (Grid 12) := box27141_4_gram22_run32Rows.map Grid.ofRows
private theorem box27141_4_gram22_run32_eq : (box27141_4_gram22_run0.bind (run row27141Orientation.signs 18 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a287)) = box27141_4_gram22_run32 := by decide +kernel

private theorem box27141_4_gram22_run : box27141_4_gram21_left.bind (run row27141Orientation.signs 50 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a28786948094a064a8918261863184909840634084308694a19480946094a96490648463a65390438631634084a68694a36493648493a891603193a463a46394a964) = box27141_4_gram22_run32 :=
  run_from_eq row27141Orientation.signs 32 18 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a28786948094a064a8918261863184909840634084308694a19480946094a96490648463a65390438631634084a68694a36493648493a891603193a463a46394a964 box27141_4_gram22_run0_eq (box27141_4_gram22_run32_eq)

def box27141_4_gram22 : Tree 12 := .close 50 0xa5325261532132a021303210a28732a6216552a35263a653a062826132a021608640a28786948094a064a8918261863184909840634084308694a19480946094a96490648463a65390438631634084a68694a36493648493a891603193a463a46394a964
private theorem box27141_4_gram22_checked : box27141_4_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram22_run (by decide +kernel)

private def box27141_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram21_right.bind (run row27141Orientation.signs 15 0x8694213084a68694325084a68694526184a686948493a8916394a194a964))).map Grid.toRows)
private def box27141_4_gram23_run0 : Option (Grid 12) := box27141_4_gram23_run0Rows.map Grid.ofRows
private theorem box27141_4_gram23_run0_eq : (box27141_4_gram21_right.bind (run row27141Orientation.signs 15 0x8694213084a68694325084a68694526184a686948493a8916394a194a964)) = box27141_4_gram23_run0 := by decide +kernel

private theorem box27141_4_gram23_run : box27141_4_gram21_right.bind (run row27141Orientation.signs 15 0x8694213084a68694325084a68694526184a686948493a8916394a194a964) = box27141_4_gram23_run0 :=
  box27141_4_gram23_run0_eq

private def box27141_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram23_run0 0 0 1 6 (125512587140119) false).map Grid.toRows)
private def box27141_4_gram23_left : Option (Grid 12) := box27141_4_gram23_leftRows.map Grid.ofRows
private theorem box27141_4_gram23_left_eq : splitChild? row27141Orientation.signs box27141_4_gram23_run0 0 0 1 6 (125512587140119) false = box27141_4_gram23_left := by decide +kernel

private def box27141_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram23_run0 0 0 1 6 (125512587140119) true).map Grid.toRows)
private def box27141_4_gram23_right : Option (Grid 12) := box27141_4_gram23_rightRows.map Grid.ofRows
private theorem box27141_4_gram23_right_eq : splitChild? row27141Orientation.signs box27141_4_gram23_run0 0 0 1 6 (125512587140119) true = box27141_4_gram23_right := by decide +kernel

private def box27141_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram23_left.bind (run row27141Orientation.signs 11 0x409690a49084a964a0648463a6538653536163416041))).map Grid.toRows)
private def box27141_4_gram24_run0 : Option (Grid 12) := box27141_4_gram24_run0Rows.map Grid.ofRows
private theorem box27141_4_gram24_run0_eq : (box27141_4_gram23_left.bind (run row27141Orientation.signs 11 0x409690a49084a964a0648463a6538653536163416041)) = box27141_4_gram24_run0 := by decide +kernel

private theorem box27141_4_gram24_run : box27141_4_gram23_left.bind (run row27141Orientation.signs 11 0x409690a49084a964a0648463a6538653536163416041) = box27141_4_gram24_run0 :=
  box27141_4_gram24_run0_eq

def box27141_4_gram24 : Tree 12 := .close 11 0x409690a49084a964a0648463a6538653536163416041
private theorem box27141_4_gram24_checked : box27141_4_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram24_run (by decide +kernel)

private def box27141_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram23_right.bind (run row27141Orientation.signs 19 0x826182a78694a8638463a263a65398b153616341863132506340b165b6915261506160416031))).map Grid.toRows)
private def box27141_4_gram25_run0 : Option (Grid 12) := box27141_4_gram25_run0Rows.map Grid.ofRows
private theorem box27141_4_gram25_run0_eq : (box27141_4_gram23_right.bind (run row27141Orientation.signs 19 0x826182a78694a8638463a263a65398b153616341863132506340b165b6915261506160416031)) = box27141_4_gram25_run0 := by decide +kernel

private theorem box27141_4_gram25_run : box27141_4_gram23_right.bind (run row27141Orientation.signs 19 0x826182a78694a8638463a263a65398b153616341863132506340b165b6915261506160416031) = box27141_4_gram25_run0 :=
  box27141_4_gram25_run0_eq

def box27141_4_gram25 : Tree 12 := .close 19 0x826182a78694a8638463a263a65398b153616341863132506340b165b6915261506160416031
private theorem box27141_4_gram25_checked : box27141_4_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram25_run (by decide +kernel)

def box27141_4_gram23 : Tree 12 := .split 15 0x8694213084a68694325084a68694526184a686948493a8916394a194a964 1 6 (125512587140119) box27141_4_gram24 box27141_4_gram25
private theorem box27141_4_gram23_checked : box27141_4_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram23_run box27141_4_gram23_left_eq box27141_4_gram23_right_eq box27141_4_gram24_checked box27141_4_gram25_checked

def box27141_4_gram21 : Tree 12 := .split 3 0x504154615061 4 6 (-62743189570006) box27141_4_gram22 box27141_4_gram23
private theorem box27141_4_gram21_checked : box27141_4_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram21_run box27141_4_gram21_left_eq box27141_4_gram21_right_eq box27141_4_gram22_checked box27141_4_gram23_checked

private def box27141_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram20_right.bind (run row27141Orientation.signs 32 0x65212130612052103210216552a350a35263a06232a021303210a287216552a3a263a062638182613250a2878694846363818261526121308694846384a68694a891325084a998b1a891504186316340b165a164b6915461526150616041))).map Grid.toRows)
private def box27141_4_gram26_run0 : Option (Grid 12) := box27141_4_gram26_run0Rows.map Grid.ofRows
private theorem box27141_4_gram26_run0_eq : (box27141_4_gram20_right.bind (run row27141Orientation.signs 32 0x65212130612052103210216552a350a35263a06232a021303210a287216552a3a263a062638182613250a2878694846363818261526121308694846384a68694a891325084a998b1a891504186316340b165a164b6915461526150616041)) = box27141_4_gram26_run0 := by decide +kernel

private def box27141_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram26_run0.bind (run row27141Orientation.signs 15 0x65212130612052103210216552a350a35263a06232a021303210a2872165))).map Grid.toRows)
private def box27141_4_gram26_run32 : Option (Grid 12) := box27141_4_gram26_run32Rows.map Grid.ofRows
private theorem box27141_4_gram26_run32_eq : (box27141_4_gram26_run0.bind (run row27141Orientation.signs 15 0x65212130612052103210216552a350a35263a06232a021303210a2872165)) = box27141_4_gram26_run32 := by decide +kernel

private theorem box27141_4_gram26_run : box27141_4_gram20_right.bind (run row27141Orientation.signs 47 0x65212130612052103210216552a350a35263a06232a021303210a287216552a3a263a062638182613250a2878694846363818261526121308694846384a68694a891325084a998b1a891504186316340b165a164b6915461526150616041) = box27141_4_gram26_run32 :=
  run_from_eq row27141Orientation.signs 32 15 0x65212130612052103210216552a350a35263a06232a021303210a287216552a3a263a062638182613250a2878694846363818261526121308694846384a68694a891325084a998b1a891504186316340b165a164b6915461526150616041 box27141_4_gram26_run0_eq (box27141_4_gram26_run32_eq)

def box27141_4_gram26 : Tree 12 := .close 47 0x65212130612052103210216552a350a35263a06232a021303210a287216552a3a263a062638182613250a2878694846363818261526121308694846384a68694a891325084a998b1a891504186316340b165a164b6915461526150616041
private theorem box27141_4_gram26_checked : box27141_4_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram26_run (by decide +kernel)

def box27141_4_gram20 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (136958655073413) box27141_4_gram21 box27141_4_gram26
private theorem box27141_4_gram20_checked : box27141_4_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram20_run box27141_4_gram20_left_eq box27141_4_gram20_right_eq box27141_4_gram21_checked box27141_4_gram26_checked

private def box27141_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram19_right.bind (run row27141Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27141_4_gram27_run0 : Option (Grid 12) := box27141_4_gram27_run0Rows.map Grid.ofRows
private theorem box27141_4_gram27_run0_eq : (box27141_4_gram19_right.bind (run row27141Orientation.signs 1 0xa964)) = box27141_4_gram27_run0 := by decide +kernel

private theorem box27141_4_gram27_run : box27141_4_gram19_right.bind (run row27141Orientation.signs 1 0xa964) = box27141_4_gram27_run0 :=
  box27141_4_gram27_run0_eq

private def box27141_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram27_run0 0 0 1 6 (136958655073413) false).map Grid.toRows)
private def box27141_4_gram27_left : Option (Grid 12) := box27141_4_gram27_leftRows.map Grid.ofRows
private theorem box27141_4_gram27_left_eq : splitChild? row27141Orientation.signs box27141_4_gram27_run0 0 0 1 6 (136958655073413) false = box27141_4_gram27_left := by decide +kernel

private def box27141_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram27_run0 0 0 1 6 (136958655073413) true).map Grid.toRows)
private def box27141_4_gram27_right : Option (Grid 12) := box27141_4_gram27_rightRows.map Grid.ofRows
private theorem box27141_4_gram27_right_eq : splitChild? row27141Orientation.signs box27141_4_gram27_run0 0 0 1 6 (136958655073413) true = box27141_4_gram27_right := by decide +kernel

private def box27141_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram27_left.bind (run row27141Orientation.signs 24 0xb18661848164846386b1b68186418640b16584638631b64086b9b465b06584a3a8915461634154606310a16450616041))).map Grid.toRows)
private def box27141_4_gram28_run0 : Option (Grid 12) := box27141_4_gram28_run0Rows.map Grid.ofRows
private theorem box27141_4_gram28_run0_eq : (box27141_4_gram27_left.bind (run row27141Orientation.signs 24 0xb18661848164846386b1b68186418640b16584638631b64086b9b465b06584a3a8915461634154606310a16450616041)) = box27141_4_gram28_run0 := by decide +kernel

private theorem box27141_4_gram28_run : box27141_4_gram27_left.bind (run row27141Orientation.signs 24 0xb18661848164846386b1b68186418640b16584638631b64086b9b465b06584a3a8915461634154606310a16450616041) = box27141_4_gram28_run0 :=
  box27141_4_gram28_run0_eq

def box27141_4_gram28 : Tree 12 := .close 24 0xb18661848164846386b1b68186418640b16584638631b64086b9b465b06584a3a8915461634154606310a16450616041
private theorem box27141_4_gram28_checked : box27141_4_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram28_run (by decide +kernel)

private def box27141_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram27_right.bind (run row27141Orientation.signs 9 0x325086b998b15041b165b691546152615061))).map Grid.toRows)
private def box27141_4_gram29_run0 : Option (Grid 12) := box27141_4_gram29_run0Rows.map Grid.ofRows
private theorem box27141_4_gram29_run0_eq : (box27141_4_gram27_right.bind (run row27141Orientation.signs 9 0x325086b998b15041b165b691546152615061)) = box27141_4_gram29_run0 := by decide +kernel

private theorem box27141_4_gram29_run : box27141_4_gram27_right.bind (run row27141Orientation.signs 9 0x325086b998b15041b165b691546152615061) = box27141_4_gram29_run0 :=
  box27141_4_gram29_run0_eq

private def box27141_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram29_run0 0 0 4 6 (-32851023141942) false).map Grid.toRows)
private def box27141_4_gram29_left : Option (Grid 12) := box27141_4_gram29_leftRows.map Grid.ofRows
private theorem box27141_4_gram29_left_eq : splitChild? row27141Orientation.signs box27141_4_gram29_run0 0 0 4 6 (-32851023141942) false = box27141_4_gram29_left := by decide +kernel

private def box27141_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram29_run0 0 0 4 6 (-32851023141942) true).map Grid.toRows)
private def box27141_4_gram29_right : Option (Grid 12) := box27141_4_gram29_rightRows.map Grid.ofRows
private theorem box27141_4_gram29_right_eq : splitChild? row27141Orientation.signs box27141_4_gram29_run0 0 0 4 6 (-32851023141942) true = box27141_4_gram29_right := by decide +kernel

private def box27141_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram29_left.bind (run row27141Orientation.signs 14 0x8694213084a68694325084a6869484a3a8915261a964a16460412130))).map Grid.toRows)
private def box27141_4_gram30_run0 : Option (Grid 12) := box27141_4_gram30_run0Rows.map Grid.ofRows
private theorem box27141_4_gram30_run0_eq : (box27141_4_gram29_left.bind (run row27141Orientation.signs 14 0x8694213084a68694325084a6869484a3a8915261a964a16460412130)) = box27141_4_gram30_run0 := by decide +kernel

private theorem box27141_4_gram30_run : box27141_4_gram29_left.bind (run row27141Orientation.signs 14 0x8694213084a68694325084a6869484a3a8915261a964a16460412130) = box27141_4_gram30_run0 :=
  box27141_4_gram30_run0_eq

private def box27141_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram30_run0 0 0 1 6 (148404723006707) false).map Grid.toRows)
private def box27141_4_gram30_left : Option (Grid 12) := box27141_4_gram30_leftRows.map Grid.ofRows
private theorem box27141_4_gram30_left_eq : splitChild? row27141Orientation.signs box27141_4_gram30_run0 0 0 1 6 (148404723006707) false = box27141_4_gram30_left := by decide +kernel

private def box27141_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram30_run0 0 0 1 6 (148404723006707) true).map Grid.toRows)
private def box27141_4_gram30_right : Option (Grid 12) := box27141_4_gram30_rightRows.map Grid.ofRows
private theorem box27141_4_gram30_right_eq : splitChild? row27141Orientation.signs box27141_4_gram30_run0 0 0 1 6 (148404723006707) true = box27141_4_gram30_right := by decide +kernel

private def box27141_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram30_left.bind (run row27141Orientation.signs 29 0xa28782968694a8648463a263a65398b1638192818261534132508640541082a78694918480648463a25354615261506163416041863163406310))).map Grid.toRows)
private def box27141_4_gram31_run0 : Option (Grid 12) := box27141_4_gram31_run0Rows.map Grid.ofRows
private theorem box27141_4_gram31_run0_eq : (box27141_4_gram30_left.bind (run row27141Orientation.signs 29 0xa28782968694a8648463a263a65398b1638192818261534132508640541082a78694918480648463a25354615261506163416041863163406310)) = box27141_4_gram31_run0 := by decide +kernel

private theorem box27141_4_gram31_run : box27141_4_gram30_left.bind (run row27141Orientation.signs 29 0xa28782968694a8648463a263a65398b1638192818261534132508640541082a78694918480648463a25354615261506163416041863163406310) = box27141_4_gram31_run0 :=
  box27141_4_gram31_run0_eq

def box27141_4_gram31 : Tree 12 := .close 29 0xa28782968694a8648463a263a65398b1638192818261534132508640541082a78694918480648463a25354615261506163416041863163406310
private theorem box27141_4_gram31_checked : box27141_4_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram31_run (by decide +kernel)

private def box27141_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram30_right.bind (run row27141Orientation.signs 28 0x81628261219882a786949184a8638463a263a65398b18261325086406340b165869491848463b69152618061506163416041863163406310))).map Grid.toRows)
private def box27141_4_gram32_run0 : Option (Grid 12) := box27141_4_gram32_run0Rows.map Grid.ofRows
private theorem box27141_4_gram32_run0_eq : (box27141_4_gram30_right.bind (run row27141Orientation.signs 28 0x81628261219882a786949184a8638463a263a65398b18261325086406340b165869491848463b69152618061506163416041863163406310)) = box27141_4_gram32_run0 := by decide +kernel

private theorem box27141_4_gram32_run : box27141_4_gram30_right.bind (run row27141Orientation.signs 28 0x81628261219882a786949184a8638463a263a65398b18261325086406340b165869491848463b69152618061506163416041863163406310) = box27141_4_gram32_run0 :=
  box27141_4_gram32_run0_eq

def box27141_4_gram32 : Tree 12 := .close 28 0x81628261219882a786949184a8638463a263a65398b18261325086406340b165869491848463b69152618061506163416041863163406310
private theorem box27141_4_gram32_checked : box27141_4_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram32_run (by decide +kernel)

def box27141_4_gram30 : Tree 12 := .split 14 0x8694213084a68694325084a6869484a3a8915261a964a16460412130 1 6 (148404723006707) box27141_4_gram31 box27141_4_gram32
private theorem box27141_4_gram30_checked : box27141_4_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram30_run box27141_4_gram30_left_eq box27141_4_gram30_right_eq box27141_4_gram31_checked box27141_4_gram32_checked

private def box27141_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram29_right.bind (run row27141Orientation.signs 32 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681b48192815041325086b982a7b1659184a8648463a25398b154b1b681b4815261864021309184a364806484635463634186313250634063105261506160412130))).map Grid.toRows)
private def box27141_4_gram33_run0 : Option (Grid 12) := box27141_4_gram33_run0Rows.map Grid.ofRows
private theorem box27141_4_gram33_run0_eq : (box27141_4_gram29_right.bind (run row27141Orientation.signs 32 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681b48192815041325086b982a7b1659184a8648463a25398b154b1b681b4815261864021309184a364806484635463634186313250634063105261506160412130)) = box27141_4_gram33_run0 := by decide +kernel

private def box27141_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram33_run0.bind (run row27141Orientation.signs 21 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681))).map Grid.toRows)
private def box27141_4_gram33_run32 : Option (Grid 12) := box27141_4_gram33_run32Rows.map Grid.ofRows
private theorem box27141_4_gram33_run32_eq : (box27141_4_gram33_run0.bind (run row27141Orientation.signs 21 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681)) = box27141_4_gram33_run32 := by decide +kernel

private theorem box27141_4_gram33_run : box27141_4_gram29_right.bind (run row27141Orientation.signs 53 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681b48192815041325086b982a7b1659184a8648463a25398b154b1b681b4815261864021309184a364806484635463634186313250634063105261506160412130) = box27141_4_gram33_run32 :=
  run_from_eq row27141Orientation.signs 32 21 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681b48192815041325086b982a7b1659184a8648463a25398b154b1b681b4815261864021309184a364806484635463634186313250634063105261506160412130 box27141_4_gram33_run0_eq (box27141_4_gram33_run32_eq)

def box27141_4_gram33 : Tree 12 := .close 53 0x21b882a78296a8648463a25386b1b2815341325086402130b296529686948094906298b195b154b1b681b48192815041325086b982a7b1659184a8648463a25398b154b1b681b4815261864021309184a364806484635463634186313250634063105261506160412130
private theorem box27141_4_gram33_checked : box27141_4_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram33_run (by decide +kernel)

def box27141_4_gram29 : Tree 12 := .split 9 0x325086b998b15041b165b691546152615061 4 6 (-32851023141942) box27141_4_gram30 box27141_4_gram33
private theorem box27141_4_gram29_checked : box27141_4_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram29_run box27141_4_gram29_left_eq box27141_4_gram29_right_eq box27141_4_gram30_checked box27141_4_gram33_checked

def box27141_4_gram27 : Tree 12 := .split 1 0xa964 1 6 (136958655073413) box27141_4_gram28 box27141_4_gram29
private theorem box27141_4_gram27_checked : box27141_4_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram27_run box27141_4_gram27_left_eq box27141_4_gram27_right_eq box27141_4_gram28_checked box27141_4_gram29_checked

def box27141_4_gram19 : Tree 12 := .split 0 0x0 4 6 (-47797106355974) box27141_4_gram20 box27141_4_gram27
private theorem box27141_4_gram19_checked : box27141_4_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram19_run box27141_4_gram19_left_eq box27141_4_gram19_right_eq box27141_4_gram20_checked box27141_4_gram27_checked

private def box27141_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram18_right.bind (run row27141Orientation.signs 3 0x7062b6916041))).map Grid.toRows)
private def box27141_4_gram34_run0 : Option (Grid 12) := box27141_4_gram34_run0Rows.map Grid.ofRows
private theorem box27141_4_gram34_run0_eq : (box27141_4_gram18_right.bind (run row27141Orientation.signs 3 0x7062b6916041)) = box27141_4_gram34_run0 := by decide +kernel

private theorem box27141_4_gram34_run : box27141_4_gram18_right.bind (run row27141Orientation.signs 3 0x7062b6916041) = box27141_4_gram34_run0 :=
  box27141_4_gram34_run0_eq

private def box27141_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram34_run0 0 0 4 6 (-47797106355974) false).map Grid.toRows)
private def box27141_4_gram34_left : Option (Grid 12) := box27141_4_gram34_leftRows.map Grid.ofRows
private theorem box27141_4_gram34_left_eq : splitChild? row27141Orientation.signs box27141_4_gram34_run0 0 0 4 6 (-47797106355974) false = box27141_4_gram34_left := by decide +kernel

private def box27141_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram34_run0 0 0 4 6 (-47797106355974) true).map Grid.toRows)
private def box27141_4_gram34_right : Option (Grid 12) := box27141_4_gram34_rightRows.map Grid.ofRows
private theorem box27141_4_gram34_right_eq : splitChild? row27141Orientation.signs box27141_4_gram34_run0 0 0 4 6 (-47797106355974) true = box27141_4_gram34_right := by decide +kernel

private def box27141_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram34_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_4_gram35_run0 : Option (Grid 12) := box27141_4_gram35_run0Rows.map Grid.ofRows
private theorem box27141_4_gram35_run0_eq : (box27141_4_gram34_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_4_gram35_run0 := by decide +kernel

private theorem box27141_4_gram35_run : box27141_4_gram34_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_4_gram35_run0 :=
  box27141_4_gram35_run0_eq

def box27141_4_gram35 : Tree 12 := .close 1 0x6041
private theorem box27141_4_gram35_checked : box27141_4_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram35_run (by decide +kernel)

private theorem box27141_4_gram36_run : box27141_4_gram34_right.bind (run row27141Orientation.signs 0 0x0) = box27141_4_gram34_right :=
  run_from_zero row27141Orientation.signs 0 box27141_4_gram34_right

private def box27141_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram34_right 0 0 1 6 (182742926806589) false).map Grid.toRows)
private def box27141_4_gram36_left : Option (Grid 12) := box27141_4_gram36_leftRows.map Grid.ofRows
private theorem box27141_4_gram36_left_eq : splitChild? row27141Orientation.signs box27141_4_gram34_right 0 0 1 6 (182742926806589) false = box27141_4_gram36_left := by decide +kernel

private def box27141_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram34_right 0 0 1 6 (182742926806589) true).map Grid.toRows)
private def box27141_4_gram36_right : Option (Grid 12) := box27141_4_gram36_rightRows.map Grid.ofRows
private theorem box27141_4_gram36_right_eq : splitChild? row27141Orientation.signs box27141_4_gram34_right 0 0 1 6 (182742926806589) true = box27141_4_gram36_right := by decide +kernel

private def box27141_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram36_left.bind (run row27141Orientation.signs 20 0x425032502130526332505263325086b942a6526398b150413250b165546152615061634163406310))).map Grid.toRows)
private def box27141_4_gram37_run0 : Option (Grid 12) := box27141_4_gram37_run0Rows.map Grid.ofRows
private theorem box27141_4_gram37_run0_eq : (box27141_4_gram36_left.bind (run row27141Orientation.signs 20 0x425032502130526332505263325086b942a6526398b150413250b165546152615061634163406310)) = box27141_4_gram37_run0 := by decide +kernel

private theorem box27141_4_gram37_run : box27141_4_gram36_left.bind (run row27141Orientation.signs 20 0x425032502130526332505263325086b942a6526398b150413250b165546152615061634163406310) = box27141_4_gram37_run0 :=
  box27141_4_gram37_run0_eq

private def box27141_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram37_run0 0 0 4 6 (-32851023141942) false).map Grid.toRows)
private def box27141_4_gram37_left : Option (Grid 12) := box27141_4_gram37_leftRows.map Grid.ofRows
private theorem box27141_4_gram37_left_eq : splitChild? row27141Orientation.signs box27141_4_gram37_run0 0 0 4 6 (-32851023141942) false = box27141_4_gram37_left := by decide +kernel

private def box27141_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_4_gram37_run0 0 0 4 6 (-32851023141942) true).map Grid.toRows)
private def box27141_4_gram37_right : Option (Grid 12) := box27141_4_gram37_rightRows.map Grid.ofRows
private theorem box27141_4_gram37_right_eq : splitChild? row27141Orientation.signs box27141_4_gram37_run0 0 0 4 6 (-32851023141942) true = box27141_4_gram37_right := by decide +kernel

private def box27141_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram37_left.bind (run row27141Orientation.signs 21 0x21b882a7b296b283a8918291216082a7b365a9649264a1649164a863a2634263a6536341604186316340))).map Grid.toRows)
private def box27141_4_gram38_run0 : Option (Grid 12) := box27141_4_gram38_run0Rows.map Grid.ofRows
private theorem box27141_4_gram38_run0_eq : (box27141_4_gram37_left.bind (run row27141Orientation.signs 21 0x21b882a7b296b283a8918291216082a7b365a9649264a1649164a863a2634263a6536341604186316340)) = box27141_4_gram38_run0 := by decide +kernel

private theorem box27141_4_gram38_run : box27141_4_gram37_left.bind (run row27141Orientation.signs 21 0x21b882a7b296b283a8918291216082a7b365a9649264a1649164a863a2634263a6536341604186316340) = box27141_4_gram38_run0 :=
  box27141_4_gram38_run0_eq

def box27141_4_gram38 : Tree 12 := .close 21 0x21b882a7b296b283a8918291216082a7b365a9649264a1649164a863a2634263a6536341604186316340
private theorem box27141_4_gram38_checked : box27141_4_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box27141_4_gram38_run (by decide +kernel)

private def box27141_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram37_right.bind (run row27141Orientation.signs 32 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6706476a2a072a28774a6706476a282b1a891b28182a7a28774a6a25376a298b182b1a891b2962165a9649264a1649164a0645463a26352634263a65363416340))).map Grid.toRows)
private def box27141_4_gram39_run0 : Option (Grid 12) := box27141_4_gram39_run0Rows.map Grid.ofRows
private theorem box27141_4_gram39_run0_eq : (box27141_4_gram37_right.bind (run row27141Orientation.signs 32 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6706476a2a072a28774a6706476a282b1a891b28182a7a28774a6a25376a298b182b1a891b2962165a9649264a1649164a0645463a26352634263a65363416340)) = box27141_4_gram39_run0 := by decide +kernel

private def box27141_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram39_run0.bind (run row27141Orientation.signs 32 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6))).map Grid.toRows)
private def box27141_4_gram39_run32 : Option (Grid 12) := box27141_4_gram39_run32Rows.map Grid.ofRows
private theorem box27141_4_gram39_run32_eq : (box27141_4_gram39_run0.bind (run row27141Orientation.signs 32 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6)) = box27141_4_gram39_run32 := by decide +kernel

private def box27141_4_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram39_run32.bind (run row27141Orientation.signs 32 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a891))).map Grid.toRows)
private def box27141_4_gram39_run64 : Option (Grid 12) := box27141_4_gram39_run64Rows.map Grid.ofRows
private theorem box27141_4_gram39_run64_eq : (box27141_4_gram39_run32.bind (run row27141Orientation.signs 32 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a891)) = box27141_4_gram39_run64 := by decide +kernel

private def box27141_4_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram39_run64.bind (run row27141Orientation.signs 22 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a470645463))).map Grid.toRows)
private def box27141_4_gram39_run96 : Option (Grid 12) := box27141_4_gram39_run96Rows.map Grid.ofRows
private theorem box27141_4_gram39_run96_eq : (box27141_4_gram39_run64.bind (run row27141Orientation.signs 22 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a470645463)) = box27141_4_gram39_run96 := by decide +kernel

private theorem box27141_4_gram39_run : box27141_4_gram37_right.bind (run row27141Orientation.signs 118 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6706476a2a072a28774a6706476a282b1a891b28182a7a28774a6a25376a298b182b1a891b2962165a9649264a1649164a0645463a26352634263a65363416340) = box27141_4_gram39_run96 :=
  run_from_eq row27141Orientation.signs 32 86 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6706476a2a072a28774a6706476a282b1a891b28182a7a28774a6a25376a298b182b1a891b2962165a9649264a1649164a0645463a26352634263a65363416340 box27141_4_gram39_run0_eq (run_from_eq row27141Orientation.signs 32 54 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6 box27141_4_gram39_run32_eq (run_from_eq row27141Orientation.signs 32 22 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a891 box27141_4_gram39_run64_eq (box27141_4_gram39_run96_eq)))

def box27141_4_gram39 : Tree 12 := .close 118 0x70647462706274a0764074a660a4a0647064a653a0727062534154a0425076406340a28774a660a4706454635263a653a25376a2a0727462706282b1a891534154a042503250a9406340a1402130a28774a6216560a4a064706454635263a653a253a0727462906282b1a89192815341504154a042503250a940a140213082a7a28774a670645263a25376a2a0729062a8919281504154a03250a14082a7a287706450a3a072a891a14074a6706476a2a072a28774a6706476a282b1a891b28182a7a28774a6a25376a298b182b1a891b2962165a9649264a1649164a0645463a26352634263a65363416340
private theorem box27141_4_gram39_checked : box27141_4_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram39_run (by decide +kernel)

def box27141_4_gram37 : Tree 12 := .split 20 0x425032502130526332505263325086b942a6526398b150413250b165546152615061634163406310 4 6 (-32851023141942) box27141_4_gram38 box27141_4_gram39
private theorem box27141_4_gram37_checked : box27141_4_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box27141_4_gram37_run box27141_4_gram37_left_eq box27141_4_gram37_right_eq box27141_4_gram38_checked box27141_4_gram39_checked

private def box27141_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_4_gram36_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_4_gram40_run0 : Option (Grid 12) := box27141_4_gram40_run0Rows.map Grid.ofRows
private theorem box27141_4_gram40_run0_eq : (box27141_4_gram36_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_4_gram40_run0 := by decide +kernel

private theorem box27141_4_gram40_run : box27141_4_gram36_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_4_gram40_run0 :=
  box27141_4_gram40_run0_eq

def box27141_4_gram40 : Tree 12 := .close 1 0x6041
private theorem box27141_4_gram40_checked : box27141_4_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box27141_4_gram40_run (by decide +kernel)

def box27141_4_gram36 : Tree 12 := .split 0 0x0 1 6 (182742926806589) box27141_4_gram37 box27141_4_gram40
private theorem box27141_4_gram36_checked : box27141_4_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram36_run box27141_4_gram36_left_eq box27141_4_gram36_right_eq box27141_4_gram37_checked box27141_4_gram40_checked

def box27141_4_gram34 : Tree 12 := .split 3 0x7062b6916041 4 6 (-47797106355974) box27141_4_gram35 box27141_4_gram36
private theorem box27141_4_gram34_checked : box27141_4_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram34_run box27141_4_gram34_left_eq box27141_4_gram34_right_eq box27141_4_gram35_checked box27141_4_gram36_checked

def box27141_4_gram18 : Tree 12 := .split 0 0x0 1 6 (159850790940001) box27141_4_gram19 box27141_4_gram34
private theorem box27141_4_gram18_checked : box27141_4_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram18_run box27141_4_gram18_left_eq box27141_4_gram18_right_eq box27141_4_gram19_checked box27141_4_gram34_checked

def box27141_4_gram12 : Tree 12 := .split 1 0xb691 4 6 (-77689272784038) box27141_4_gram13 box27141_4_gram18
private theorem box27141_4_gram12_checked : box27141_4_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_4_gram12_run box27141_4_gram12_left_eq box27141_4_gram12_right_eq box27141_4_gram13_checked box27141_4_gram18_checked

def box27141_4_gram0 : Tree 12 := .split 14 0x21303210213032102130321054a3a04376a298b1b041904121303210 1 6 (114066519206825) box27141_4_gram1 box27141_4_gram12
private theorem box27141_4_gram0_checked : box27141_4_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_4_start = true :=
  Tree.checkToFrom_split_eq box27141_4_gram0_run box27141_4_gram0_left_eq box27141_4_gram0_right_eq box27141_4_gram1_checked box27141_4_gram12_checked

def box27141_4 : CoherenceTree 12 := .box box27141_4_gram0

theorem box27141_4_checked : box27141_4.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27141_4_gram0)
    box27141_4_start_eq box27141_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
