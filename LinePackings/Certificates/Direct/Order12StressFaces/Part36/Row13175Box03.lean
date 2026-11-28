module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box13175_3_start : Option (Grid 12) := box13175_3_startRows.map Grid.ofRows
private theorem box13175_3_start_eq : (some (angleStart row13175Pattern row13175Cuts (204896190859312, 205265626766245))) = box13175_3_start := by decide +kernel

private def box13175_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270))).map Grid.toRows)
private def box13175_3_gram0_run0 : Option (Grid 12) := box13175_3_gram0_run0Rows.map Grid.ofRows
private theorem box13175_3_gram0_run0_eq : (box13175_3_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270)) = box13175_3_gram0_run0 := by decide +kernel

private theorem box13175_3_gram0_run : box13175_3_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270) = box13175_3_gram0_run0 :=
  box13175_3_gram0_run0_eq

private def box13175_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram0_run0 0 0 4 7 (-116449574837906) false).map Grid.toRows)
private def box13175_3_gram0_left : Option (Grid 12) := box13175_3_gram0_leftRows.map Grid.ofRows
private theorem box13175_3_gram0_left_eq : splitChild? row13175Orientation.signs box13175_3_gram0_run0 0 0 4 7 (-116449574837906) false = box13175_3_gram0_left := by decide +kernel

private def box13175_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram0_run0 0 0 4 7 (-116449574837906) true).map Grid.toRows)
private def box13175_3_gram0_right : Option (Grid 12) := box13175_3_gram0_rightRows.map Grid.ofRows
private theorem box13175_3_gram0_right_eq : splitChild? row13175Orientation.signs box13175_3_gram0_run0 0 0 4 7 (-116449574837906) true = box13175_3_gram0_right := by decide +kernel

private def box13175_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_3_gram1_run0 : Option (Grid 12) := box13175_3_gram1_run0Rows.map Grid.ofRows
private theorem box13175_3_gram1_run0_eq : (box13175_3_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_3_gram1_run0 := by decide +kernel

private theorem box13175_3_gram1_run : box13175_3_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_3_gram1_run0 :=
  box13175_3_gram1_run0_eq

def box13175_3_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_3_gram1_checked : box13175_3_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_3_gram1_run (by decide +kernel)

private def box13175_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554a797b4))).map Grid.toRows)
private def box13175_3_gram2_run0 : Option (Grid 12) := box13175_3_gram2_run0Rows.map Grid.ofRows
private theorem box13175_3_gram2_run0_eq : (box13175_3_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554a797b4)) = box13175_3_gram2_run0 := by decide +kernel

private theorem box13175_3_gram2_run : box13175_3_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554a797b4) = box13175_3_gram2_run0 :=
  box13175_3_gram2_run0_eq

private def box13175_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram2_run0 0 0 3 4 (85126416993893) false).map Grid.toRows)
private def box13175_3_gram2_left : Option (Grid 12) := box13175_3_gram2_leftRows.map Grid.ofRows
private theorem box13175_3_gram2_left_eq : splitChild? row13175Orientation.signs box13175_3_gram2_run0 0 0 3 4 (85126416993893) false = box13175_3_gram2_left := by decide +kernel

private def box13175_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram2_run0 0 0 3 4 (85126416993893) true).map Grid.toRows)
private def box13175_3_gram2_right : Option (Grid 12) := box13175_3_gram2_rightRows.map Grid.ofRows
private theorem box13175_3_gram2_right_eq : splitChild? row13175Orientation.signs box13175_3_gram2_run0 0 0 3 4 (85126416993893) true = box13175_3_gram2_right := by decide +kernel

private def box13175_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram2_left.bind (run row13175Orientation.signs 2 0x84b34031))).map Grid.toRows)
private def box13175_3_gram3_run0 : Option (Grid 12) := box13175_3_gram3_run0Rows.map Grid.ofRows
private theorem box13175_3_gram3_run0_eq : (box13175_3_gram2_left.bind (run row13175Orientation.signs 2 0x84b34031)) = box13175_3_gram3_run0 := by decide +kernel

private theorem box13175_3_gram3_run : box13175_3_gram2_left.bind (run row13175Orientation.signs 2 0x84b34031) = box13175_3_gram3_run0 :=
  box13175_3_gram3_run0_eq

private def box13175_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram3_run0 0 0 4 7 (-77739510720159) false).map Grid.toRows)
private def box13175_3_gram3_left : Option (Grid 12) := box13175_3_gram3_leftRows.map Grid.ofRows
private theorem box13175_3_gram3_left_eq : splitChild? row13175Orientation.signs box13175_3_gram3_run0 0 0 4 7 (-77739510720159) false = box13175_3_gram3_left := by decide +kernel

private def box13175_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram3_run0 0 0 4 7 (-77739510720159) true).map Grid.toRows)
private def box13175_3_gram3_right : Option (Grid 12) := box13175_3_gram3_rightRows.map Grid.ofRows
private theorem box13175_3_gram3_right_eq : splitChild? row13175Orientation.signs box13175_3_gram3_run0 0 0 4 7 (-77739510720159) true = box13175_3_gram3_right := by decide +kernel

private def box13175_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram3_left.bind (run row13175Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box13175_3_gram4_run0 : Option (Grid 12) := box13175_3_gram4_run0Rows.map Grid.ofRows
private theorem box13175_3_gram4_run0_eq : (box13175_3_gram3_left.bind (run row13175Orientation.signs 1 0x54b7)) = box13175_3_gram4_run0 := by decide +kernel

private theorem box13175_3_gram4_run : box13175_3_gram3_left.bind (run row13175Orientation.signs 1 0x54b7) = box13175_3_gram4_run0 :=
  box13175_3_gram4_run0_eq

private def box13175_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram4_run0 0 0 3 4 (50977341075267) false).map Grid.toRows)
private def box13175_3_gram4_left : Option (Grid 12) := box13175_3_gram4_leftRows.map Grid.ofRows
private theorem box13175_3_gram4_left_eq : splitChild? row13175Orientation.signs box13175_3_gram4_run0 0 0 3 4 (50977341075267) false = box13175_3_gram4_left := by decide +kernel

private def box13175_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram4_run0 0 0 3 4 (50977341075267) true).map Grid.toRows)
private def box13175_3_gram4_right : Option (Grid 12) := box13175_3_gram4_rightRows.map Grid.ofRows
private theorem box13175_3_gram4_right_eq : splitChild? row13175Orientation.signs box13175_3_gram4_run0 0 0 3 4 (50977341075267) true = box13175_3_gram4_right := by decide +kernel

private def box13175_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram4_left.bind (run row13175Orientation.signs 11 0x97857054875395435043a3b451b45374b18381434031))).map Grid.toRows)
private def box13175_3_gram5_run0 : Option (Grid 12) := box13175_3_gram5_run0Rows.map Grid.ofRows
private theorem box13175_3_gram5_run0_eq : (box13175_3_gram4_left.bind (run row13175Orientation.signs 11 0x97857054875395435043a3b451b45374b18381434031)) = box13175_3_gram5_run0 := by decide +kernel

private theorem box13175_3_gram5_run : box13175_3_gram4_left.bind (run row13175Orientation.signs 11 0x97857054875395435043a3b451b45374b18381434031) = box13175_3_gram5_run0 :=
  box13175_3_gram5_run0_eq

private def box13175_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram5_run0 0 0 4 7 (-97094542779033) false).map Grid.toRows)
private def box13175_3_gram5_left : Option (Grid 12) := box13175_3_gram5_leftRows.map Grid.ofRows
private theorem box13175_3_gram5_left_eq : splitChild? row13175Orientation.signs box13175_3_gram5_run0 0 0 4 7 (-97094542779033) false = box13175_3_gram5_left := by decide +kernel

private def box13175_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram5_run0 0 0 4 7 (-97094542779033) true).map Grid.toRows)
private def box13175_3_gram5_right : Option (Grid 12) := box13175_3_gram5_rightRows.map Grid.ofRows
private theorem box13175_3_gram5_right_eq : splitChild? row13175Orientation.signs box13175_3_gram5_run0 0 0 4 7 (-97094542779033) true = box13175_3_gram5_right := by decide +kernel

private def box13175_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram5_left.bind (run row13175Orientation.signs 25 0xa296928595a4a9749743a2518270217093b8a9b754b774b551b45174b183b94397437043a5b754b7b3a7a3b4a1b4ba747054))).map Grid.toRows)
private def box13175_3_gram6_run0 : Option (Grid 12) := box13175_3_gram6_run0Rows.map Grid.ofRows
private theorem box13175_3_gram6_run0_eq : (box13175_3_gram5_left.bind (run row13175Orientation.signs 25 0xa296928595a4a9749743a2518270217093b8a9b754b774b551b45174b183b94397437043a5b754b7b3a7a3b4a1b4ba747054)) = box13175_3_gram6_run0 := by decide +kernel

private theorem box13175_3_gram6_run : box13175_3_gram5_left.bind (run row13175Orientation.signs 25 0xa296928595a4a9749743a2518270217093b8a9b754b774b551b45174b183b94397437043a5b754b7b3a7a3b4a1b4ba747054) = box13175_3_gram6_run0 :=
  box13175_3_gram6_run0_eq

def box13175_3_gram6 : Tree 12 := .close 25 0xa296928595a4a9749743a2518270217093b8a9b754b774b551b45174b183b94397437043a5b754b7b3a7a3b4a1b4ba747054
private theorem box13175_3_gram6_checked : box13175_3_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_3_gram6_run (by decide +kernel)

private def box13175_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram5_right.bind (run row13175Orientation.signs 26 0x429792a642a6a296a9859785a875a8738753954392714271a25142512170a5b754b76497a1b4ba74a3745374b174517497437043))).map Grid.toRows)
private def box13175_3_gram7_run0 : Option (Grid 12) := box13175_3_gram7_run0Rows.map Grid.ofRows
private theorem box13175_3_gram7_run0_eq : (box13175_3_gram5_right.bind (run row13175Orientation.signs 26 0x429792a642a6a296a9859785a875a8738753954392714271a25142512170a5b754b76497a1b4ba74a3745374b174517497437043)) = box13175_3_gram7_run0 := by decide +kernel

private theorem box13175_3_gram7_run : box13175_3_gram5_right.bind (run row13175Orientation.signs 26 0x429792a642a6a296a9859785a875a8738753954392714271a25142512170a5b754b76497a1b4ba74a3745374b174517497437043) = box13175_3_gram7_run0 :=
  box13175_3_gram7_run0_eq

def box13175_3_gram7 : Tree 12 := .close 26 0x429792a642a6a296a9859785a875a8738753954392714271a25142512170a5b754b76497a1b4ba74a3745374b174517497437043
private theorem box13175_3_gram7_checked : box13175_3_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box13175_3_gram7_run (by decide +kernel)

def box13175_3_gram5 : Tree 12 := .split 11 0x97857054875395435043a3b451b45374b18381434031 4 7 (-97094542779033) box13175_3_gram6 box13175_3_gram7
private theorem box13175_3_gram5_checked : box13175_3_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_3_gram5_run box13175_3_gram5_left_eq box13175_3_gram5_right_eq box13175_3_gram6_checked box13175_3_gram7_checked

private def box13175_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram4_right.bind (run row13175Orientation.signs 32 0x32103297219792a697a4a254a9b3a37297324231324021402130421042a7a2969271a94032402130421042a7a296a054504292713240213042a7a29692713240213097a43270a9404210a054705497439143904370435043a0414031))).map Grid.toRows)
private def box13175_3_gram8_run0 : Option (Grid 12) := box13175_3_gram8_run0Rows.map Grid.ofRows
private theorem box13175_3_gram8_run0_eq : (box13175_3_gram4_right.bind (run row13175Orientation.signs 32 0x32103297219792a697a4a254a9b3a37297324231324021402130421042a7a2969271a94032402130421042a7a296a054504292713240213042a7a29692713240213097a43270a9404210a054705497439143904370435043a0414031)) = box13175_3_gram8_run0 := by decide +kernel

private def box13175_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram8_run0.bind (run row13175Orientation.signs 14 0x32103297219792a697a4a254a9b3a372973242313240214021304210))).map Grid.toRows)
private def box13175_3_gram8_run32 : Option (Grid 12) := box13175_3_gram8_run32Rows.map Grid.ofRows
private theorem box13175_3_gram8_run32_eq : (box13175_3_gram8_run0.bind (run row13175Orientation.signs 14 0x32103297219792a697a4a254a9b3a372973242313240214021304210)) = box13175_3_gram8_run32 := by decide +kernel

private theorem box13175_3_gram8_run : box13175_3_gram4_right.bind (run row13175Orientation.signs 46 0x32103297219792a697a4a254a9b3a37297324231324021402130421042a7a2969271a94032402130421042a7a296a054504292713240213042a7a29692713240213097a43270a9404210a054705497439143904370435043a0414031) = box13175_3_gram8_run32 :=
  run_from_eq row13175Orientation.signs 32 14 0x32103297219792a697a4a254a9b3a37297324231324021402130421042a7a2969271a94032402130421042a7a296a054504292713240213042a7a29692713240213097a43270a9404210a054705497439143904370435043a0414031 box13175_3_gram8_run0_eq (box13175_3_gram8_run32_eq)

def box13175_3_gram8 : Tree 12 := .close 46 0x32103297219792a697a4a254a9b3a37297324231324021402130421042a7a2969271a94032402130421042a7a296a054504292713240213042a7a29692713240213097a43270a9404210a054705497439143904370435043a0414031
private theorem box13175_3_gram8_checked : box13175_3_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box13175_3_gram8_run (by decide +kernel)

def box13175_3_gram4 : Tree 12 := .split 1 0x54b7 3 4 (50977341075267) box13175_3_gram5 box13175_3_gram8
private theorem box13175_3_gram4_checked : box13175_3_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_3_gram4_run box13175_3_gram4_left_eq box13175_3_gram4_right_eq box13175_3_gram5_checked box13175_3_gram8_checked

private def box13175_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram3_right.bind (run row13175Orientation.signs 16 0x84759785a87551747054875395435043a5b751a751b4537454a7b1a7a8b5ba74))).map Grid.toRows)
private def box13175_3_gram9_run0 : Option (Grid 12) := box13175_3_gram9_run0Rows.map Grid.ofRows
private theorem box13175_3_gram9_run0_eq : (box13175_3_gram3_right.bind (run row13175Orientation.signs 16 0x84759785a87551747054875395435043a5b751a751b4537454a7b1a7a8b5ba74)) = box13175_3_gram9_run0 := by decide +kernel

private theorem box13175_3_gram9_run : box13175_3_gram3_right.bind (run row13175Orientation.signs 16 0x84759785a87551747054875395435043a5b751a751b4537454a7b1a7a8b5ba74) = box13175_3_gram9_run0 :=
  box13175_3_gram9_run0_eq

private def box13175_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram9_run0 0 0 3 4 (51027778057582) false).map Grid.toRows)
private def box13175_3_gram9_left : Option (Grid 12) := box13175_3_gram9_leftRows.map Grid.ofRows
private theorem box13175_3_gram9_left_eq : splitChild? row13175Orientation.signs box13175_3_gram9_run0 0 0 3 4 (51027778057582) false = box13175_3_gram9_left := by decide +kernel

private def box13175_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_3_gram9_run0 0 0 3 4 (51027778057582) true).map Grid.toRows)
private def box13175_3_gram9_right : Option (Grid 12) := box13175_3_gram9_rightRows.map Grid.ofRows
private theorem box13175_3_gram9_right_eq : splitChild? row13175Orientation.signs box13175_3_gram9_run0 0 0 3 4 (51027778057582) true = box13175_3_gram9_right := by decide +kernel

private def box13175_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram9_left.bind (run row13175Orientation.signs 17 0x90439072905292714031217093b843b79785b38553749174b9439743954370434031))).map Grid.toRows)
private def box13175_3_gram10_run0 : Option (Grid 12) := box13175_3_gram10_run0Rows.map Grid.ofRows
private theorem box13175_3_gram10_run0_eq : (box13175_3_gram9_left.bind (run row13175Orientation.signs 17 0x90439072905292714031217093b843b79785b38553749174b9439743954370434031)) = box13175_3_gram10_run0 := by decide +kernel

private theorem box13175_3_gram10_run : box13175_3_gram9_left.bind (run row13175Orientation.signs 17 0x90439072905292714031217093b843b79785b38553749174b9439743954370434031) = box13175_3_gram10_run0 :=
  box13175_3_gram10_run0_eq

def box13175_3_gram10 : Tree 12 := .close 17 0x90439072905292714031217093b843b79785b38553749174b9439743954370434031
private theorem box13175_3_gram10_checked : box13175_3_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box13175_3_gram10_run (by decide +kernel)

private def box13175_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram9_right.bind (run row13175Orientation.signs 12 0xa296a985a894a9629271a2512170a9859743914370434031))).map Grid.toRows)
private def box13175_3_gram11_run0 : Option (Grid 12) := box13175_3_gram11_run0Rows.map Grid.ofRows
private theorem box13175_3_gram11_run0_eq : (box13175_3_gram9_right.bind (run row13175Orientation.signs 12 0xa296a985a894a9629271a2512170a9859743914370434031)) = box13175_3_gram11_run0 := by decide +kernel

private theorem box13175_3_gram11_run : box13175_3_gram9_right.bind (run row13175Orientation.signs 12 0xa296a985a894a9629271a2512170a9859743914370434031) = box13175_3_gram11_run0 :=
  box13175_3_gram11_run0_eq

def box13175_3_gram11 : Tree 12 := .close 12 0xa296a985a894a9629271a2512170a9859743914370434031
private theorem box13175_3_gram11_checked : box13175_3_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box13175_3_gram11_run (by decide +kernel)

def box13175_3_gram9 : Tree 12 := .split 16 0x84759785a87551747054875395435043a5b751a751b4537454a7b1a7a8b5ba74 3 4 (51027778057582) box13175_3_gram10 box13175_3_gram11
private theorem box13175_3_gram9_checked : box13175_3_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_3_gram9_run box13175_3_gram9_left_eq box13175_3_gram9_right_eq box13175_3_gram10_checked box13175_3_gram11_checked

def box13175_3_gram3 : Tree 12 := .split 2 0x84b34031 4 7 (-77739510720159) box13175_3_gram4 box13175_3_gram9
private theorem box13175_3_gram3_checked : box13175_3_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_3_gram3_run box13175_3_gram3_left_eq box13175_3_gram3_right_eq box13175_3_gram4_checked box13175_3_gram9_checked

private def box13175_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram2_right.bind (run row13175Orientation.signs 32 0x934292314231324021304310321042a721a792a6a296923142314031a940324021304310421042a6a296a0b49143b0439043927140313270a9404310b094a0549743914390437043504340314310a0414031))).map Grid.toRows)
private def box13175_3_gram12_run0 : Option (Grid 12) := box13175_3_gram12_run0Rows.map Grid.ofRows
private theorem box13175_3_gram12_run0_eq : (box13175_3_gram2_right.bind (run row13175Orientation.signs 32 0x934292314231324021304310321042a721a792a6a296923142314031a940324021304310421042a6a296a0b49143b0439043927140313270a9404310b094a0549743914390437043504340314310a0414031)) = box13175_3_gram12_run0 := by decide +kernel

private def box13175_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_3_gram12_run0.bind (run row13175Orientation.signs 9 0x934292314231324021304310321042a721a7))).map Grid.toRows)
private def box13175_3_gram12_run32 : Option (Grid 12) := box13175_3_gram12_run32Rows.map Grid.ofRows
private theorem box13175_3_gram12_run32_eq : (box13175_3_gram12_run0.bind (run row13175Orientation.signs 9 0x934292314231324021304310321042a721a7)) = box13175_3_gram12_run32 := by decide +kernel

private theorem box13175_3_gram12_run : box13175_3_gram2_right.bind (run row13175Orientation.signs 41 0x934292314231324021304310321042a721a792a6a296923142314031a940324021304310421042a6a296a0b49143b0439043927140313270a9404310b094a0549743914390437043504340314310a0414031) = box13175_3_gram12_run32 :=
  run_from_eq row13175Orientation.signs 32 9 0x934292314231324021304310321042a721a792a6a296923142314031a940324021304310421042a6a296a0b49143b0439043927140313270a9404310b094a0549743914390437043504340314310a0414031 box13175_3_gram12_run0_eq (box13175_3_gram12_run32_eq)

def box13175_3_gram12 : Tree 12 := .close 41 0x934292314231324021304310321042a721a792a6a296923142314031a940324021304310421042a6a296a0b49143b0439043927140313270a9404310b094a0549743914390437043504340314310a0414031
private theorem box13175_3_gram12_checked : box13175_3_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_3_gram12_run (by decide +kernel)

def box13175_3_gram2 : Tree 12 := .split 6 0x74a5ba7454b774a554a797b4 3 4 (85126416993893) box13175_3_gram3 box13175_3_gram12
private theorem box13175_3_gram2_checked : box13175_3_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_3_gram2_run box13175_3_gram2_left_eq box13175_3_gram2_right_eq box13175_3_gram3_checked box13175_3_gram12_checked

def box13175_3_gram0 : Tree 12 := .split 8 0x9083213043b993b853b842a6a2763270 4 7 (-116449574837906) box13175_3_gram1 box13175_3_gram2
private theorem box13175_3_gram0_checked : box13175_3_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_3_start = true :=
  Tree.checkToFrom_split_eq box13175_3_gram0_run box13175_3_gram0_left_eq box13175_3_gram0_right_eq box13175_3_gram1_checked box13175_3_gram2_checked

def box13175_3 : CoherenceTree 12 := .box box13175_3_gram0

theorem box13175_3_checked : box13175_3.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box13175_3_gram0)
    box13175_3_start_eq box13175_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
