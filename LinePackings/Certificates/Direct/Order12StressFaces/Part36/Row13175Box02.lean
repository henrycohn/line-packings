module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13175_2_start : Option (Grid 12) := box13175_2_startRows.map Grid.ofRows
private theorem box13175_2_start_eq : (some (angleStart row13175Pattern row13175Cuts (204526754952379, 204896190859312))) = box13175_2_start := by decide +kernel

private def box13175_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270))).map Grid.toRows)
private def box13175_2_gram0_run0 : Option (Grid 12) := box13175_2_gram0_run0Rows.map Grid.ofRows
private theorem box13175_2_gram0_run0_eq : (box13175_2_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270)) = box13175_2_gram0_run0 := by decide +kernel

private theorem box13175_2_gram0_run : box13175_2_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270) = box13175_2_gram0_run0 :=
  box13175_2_gram0_run0_eq

private def box13175_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram0_run0 0 0 4 7 (-116072246419036) false).map Grid.toRows)
private def box13175_2_gram0_left : Option (Grid 12) := box13175_2_gram0_leftRows.map Grid.ofRows
private theorem box13175_2_gram0_left_eq : splitChild? row13175Orientation.signs box13175_2_gram0_run0 0 0 4 7 (-116072246419036) false = box13175_2_gram0_left := by decide +kernel

private def box13175_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram0_run0 0 0 4 7 (-116072246419036) true).map Grid.toRows)
private def box13175_2_gram0_right : Option (Grid 12) := box13175_2_gram0_rightRows.map Grid.ofRows
private theorem box13175_2_gram0_right_eq : splitChild? row13175Orientation.signs box13175_2_gram0_run0 0 0 4 7 (-116072246419036) true = box13175_2_gram0_right := by decide +kernel

private def box13175_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_2_gram1_run0 : Option (Grid 12) := box13175_2_gram1_run0Rows.map Grid.ofRows
private theorem box13175_2_gram1_run0_eq : (box13175_2_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_2_gram1_run0 := by decide +kernel

private theorem box13175_2_gram1_run : box13175_2_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_2_gram1_run0 :=
  box13175_2_gram1_run0_eq

def box13175_2_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_2_gram1_checked : box13175_2_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_2_gram1_run (by decide +kernel)

private def box13175_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram0_right.bind (run row13175Orientation.signs 4 0x74a5ba7454b774a5))).map Grid.toRows)
private def box13175_2_gram2_run0 : Option (Grid 12) := box13175_2_gram2_run0Rows.map Grid.ofRows
private theorem box13175_2_gram2_run0_eq : (box13175_2_gram0_right.bind (run row13175Orientation.signs 4 0x74a5ba7454b774a5)) = box13175_2_gram2_run0 := by decide +kernel

private theorem box13175_2_gram2_run : box13175_2_gram0_right.bind (run row13175Orientation.signs 4 0x74a5ba7454b774a5) = box13175_2_gram2_run0 :=
  box13175_2_gram2_run0_eq

private def box13175_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram2_run0 0 0 3 4 (84114984089279) false).map Grid.toRows)
private def box13175_2_gram2_left : Option (Grid 12) := box13175_2_gram2_leftRows.map Grid.ofRows
private theorem box13175_2_gram2_left_eq : splitChild? row13175Orientation.signs box13175_2_gram2_run0 0 0 3 4 (84114984089279) false = box13175_2_gram2_left := by decide +kernel

private def box13175_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram2_run0 0 0 3 4 (84114984089279) true).map Grid.toRows)
private def box13175_2_gram2_right : Option (Grid 12) := box13175_2_gram2_rightRows.map Grid.ofRows
private theorem box13175_2_gram2_right_eq : splitChild? row13175Orientation.signs box13175_2_gram2_run0 0 0 3 4 (84114984089279) true = box13175_2_gram2_right := by decide +kernel

private def box13175_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram2_left.bind (run row13175Orientation.signs 2 0x84b34031))).map Grid.toRows)
private def box13175_2_gram3_run0 : Option (Grid 12) := box13175_2_gram3_run0Rows.map Grid.ofRows
private theorem box13175_2_gram3_run0_eq : (box13175_2_gram2_left.bind (run row13175Orientation.signs 2 0x84b34031)) = box13175_2_gram3_run0 := by decide +kernel

private theorem box13175_2_gram3_run : box13175_2_gram2_left.bind (run row13175Orientation.signs 2 0x84b34031) = box13175_2_gram3_run0 :=
  box13175_2_gram3_run0_eq

private def box13175_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram3_run0 0 0 4 7 (-77213997558357) false).map Grid.toRows)
private def box13175_2_gram3_left : Option (Grid 12) := box13175_2_gram3_leftRows.map Grid.ofRows
private theorem box13175_2_gram3_left_eq : splitChild? row13175Orientation.signs box13175_2_gram3_run0 0 0 4 7 (-77213997558357) false = box13175_2_gram3_left := by decide +kernel

private def box13175_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram3_run0 0 0 4 7 (-77213997558357) true).map Grid.toRows)
private def box13175_2_gram3_right : Option (Grid 12) := box13175_2_gram3_rightRows.map Grid.ofRows
private theorem box13175_2_gram3_right_eq : splitChild? row13175Orientation.signs box13175_2_gram3_run0 0 0 4 7 (-77213997558357) true = box13175_2_gram3_right := by decide +kernel

private def box13175_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram3_left.bind (run row13175Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box13175_2_gram4_run0 : Option (Grid 12) := box13175_2_gram4_run0Rows.map Grid.ofRows
private theorem box13175_2_gram4_run0_eq : (box13175_2_gram3_left.bind (run row13175Orientation.signs 1 0x54b7)) = box13175_2_gram4_run0 := by decide +kernel

private theorem box13175_2_gram4_run : box13175_2_gram3_left.bind (run row13175Orientation.signs 1 0x54b7) = box13175_2_gram4_run0 :=
  box13175_2_gram4_run0_eq

private def box13175_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram4_run0 0 0 3 4 (49934257006582) false).map Grid.toRows)
private def box13175_2_gram4_left : Option (Grid 12) := box13175_2_gram4_leftRows.map Grid.ofRows
private theorem box13175_2_gram4_left_eq : splitChild? row13175Orientation.signs box13175_2_gram4_run0 0 0 3 4 (49934257006582) false = box13175_2_gram4_left := by decide +kernel

private def box13175_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram4_run0 0 0 3 4 (49934257006582) true).map Grid.toRows)
private def box13175_2_gram4_right : Option (Grid 12) := box13175_2_gram4_rightRows.map Grid.ofRows
private theorem box13175_2_gram4_right_eq : splitChild? row13175Orientation.signs box13175_2_gram4_run0 0 0 3 4 (49934257006582) true = box13175_2_gram4_right := by decide +kernel

private def box13175_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram4_left.bind (run row13175Orientation.signs 20 0x92719743a2713270217093b8b94391437043a3547054504393b897b451b45374b183b94381434031))).map Grid.toRows)
private def box13175_2_gram5_run0 : Option (Grid 12) := box13175_2_gram5_run0Rows.map Grid.ofRows
private theorem box13175_2_gram5_run0_eq : (box13175_2_gram4_left.bind (run row13175Orientation.signs 20 0x92719743a2713270217093b8b94391437043a3547054504393b897b451b45374b183b94381434031)) = box13175_2_gram5_run0 := by decide +kernel

private theorem box13175_2_gram5_run : box13175_2_gram4_left.bind (run row13175Orientation.signs 20 0x92719743a2713270217093b8b94391437043a3547054504393b897b451b45374b183b94381434031) = box13175_2_gram5_run0 :=
  box13175_2_gram5_run0_eq

private def box13175_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram5_run0 0 0 4 7 (-96643121988697) false).map Grid.toRows)
private def box13175_2_gram5_left : Option (Grid 12) := box13175_2_gram5_leftRows.map Grid.ofRows
private theorem box13175_2_gram5_left_eq : splitChild? row13175Orientation.signs box13175_2_gram5_run0 0 0 4 7 (-96643121988697) false = box13175_2_gram5_left := by decide +kernel

private def box13175_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_2_gram5_run0 0 0 4 7 (-96643121988697) true).map Grid.toRows)
private def box13175_2_gram5_right : Option (Grid 12) := box13175_2_gram5_rightRows.map Grid.ofRows
private theorem box13175_2_gram5_right_eq : splitChild? row13175Orientation.signs box13175_2_gram5_run0 0 0 4 7 (-96643121988697) true = box13175_2_gram5_right := by decide +kernel

private def box13175_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram5_left.bind (run row13175Orientation.signs 32 0xa296a98595a4a894a854a25484b342939243a96292714271a2514251213093b8a9b7a5b754b7b3a742a7329792a6a296a3b4a1b451b4ba74b1745174a9739743))).map Grid.toRows)
private def box13175_2_gram6_run0 : Option (Grid 12) := box13175_2_gram6_run0Rows.map Grid.ofRows
private theorem box13175_2_gram6_run0_eq : (box13175_2_gram5_left.bind (run row13175Orientation.signs 32 0xa296a98595a4a894a854a25484b342939243a96292714271a2514251213093b8a9b7a5b754b7b3a742a7329792a6a296a3b4a1b451b4ba74b1745174a9739743)) = box13175_2_gram6_run0 := by decide +kernel

private theorem box13175_2_gram6_run : box13175_2_gram5_left.bind (run row13175Orientation.signs 32 0xa296a98595a4a894a854a25484b342939243a96292714271a2514251213093b8a9b7a5b754b7b3a742a7329792a6a296a3b4a1b451b4ba74b1745174a9739743) = box13175_2_gram6_run0 :=
  box13175_2_gram6_run0_eq

def box13175_2_gram6 : Tree 12 := .close 32 0xa296a98595a4a894a854a25484b342939243a96292714271a2514251213093b8a9b7a5b754b7b3a742a7329792a6a296a3b4a1b451b4ba74b1745174a9739743
private theorem box13175_2_gram6_checked : box13175_2_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_2_gram6_run (by decide +kernel)

private def box13175_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram5_right.bind (run row13175Orientation.signs 17 0xa296a985a875a87387539543a25192702170a5b7ba74a37453745174904370434071))).map Grid.toRows)
private def box13175_2_gram7_run0 : Option (Grid 12) := box13175_2_gram7_run0Rows.map Grid.ofRows
private theorem box13175_2_gram7_run0_eq : (box13175_2_gram5_right.bind (run row13175Orientation.signs 17 0xa296a985a875a87387539543a25192702170a5b7ba74a37453745174904370434071)) = box13175_2_gram7_run0 := by decide +kernel

private theorem box13175_2_gram7_run : box13175_2_gram5_right.bind (run row13175Orientation.signs 17 0xa296a985a875a87387539543a25192702170a5b7ba74a37453745174904370434071) = box13175_2_gram7_run0 :=
  box13175_2_gram7_run0_eq

def box13175_2_gram7 : Tree 12 := .close 17 0xa296a985a875a87387539543a25192702170a5b7ba74a37453745174904370434071
private theorem box13175_2_gram7_checked : box13175_2_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box13175_2_gram7_run (by decide +kernel)

def box13175_2_gram5 : Tree 12 := .split 20 0x92719743a2713270217093b8b94391437043a3547054504393b897b451b45374b183b94381434031 4 7 (-96643121988697) box13175_2_gram6 box13175_2_gram7
private theorem box13175_2_gram5_checked : box13175_2_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_2_gram5_run box13175_2_gram5_left_eq box13175_2_gram5_right_eq box13175_2_gram6_checked box13175_2_gram7_checked

private def box13175_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram4_right.bind (run row13175Orientation.signs 32 0x74323241423121304320321042a7219792a6a296a2719271a9402130a0545042324042a7a2969271213097a4a94032404210a0549743914390435043a0414031))).map Grid.toRows)
private def box13175_2_gram8_run0 : Option (Grid 12) := box13175_2_gram8_run0Rows.map Grid.ofRows
private theorem box13175_2_gram8_run0_eq : (box13175_2_gram4_right.bind (run row13175Orientation.signs 32 0x74323241423121304320321042a7219792a6a296a2719271a9402130a0545042324042a7a2969271213097a4a94032404210a0549743914390435043a0414031)) = box13175_2_gram8_run0 := by decide +kernel

private theorem box13175_2_gram8_run : box13175_2_gram4_right.bind (run row13175Orientation.signs 32 0x74323241423121304320321042a7219792a6a296a2719271a9402130a0545042324042a7a2969271213097a4a94032404210a0549743914390435043a0414031) = box13175_2_gram8_run0 :=
  box13175_2_gram8_run0_eq

def box13175_2_gram8 : Tree 12 := .close 32 0x74323241423121304320321042a7219792a6a296a2719271a9402130a0545042324042a7a2969271213097a4a94032404210a0549743914390435043a0414031
private theorem box13175_2_gram8_checked : box13175_2_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box13175_2_gram8_run (by decide +kernel)

def box13175_2_gram4 : Tree 12 := .split 1 0x54b7 3 4 (49934257006582) box13175_2_gram5 box13175_2_gram8
private theorem box13175_2_gram4_checked : box13175_2_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_2_gram4_run box13175_2_gram4_left_eq box13175_2_gram4_right_eq box13175_2_gram5_checked box13175_2_gram8_checked

private def box13175_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram3_right.bind (run row13175Orientation.signs 32 0x32103297219792a6a985a8759174a2512170978595b3a87387539743704340715174a35470545043407170545043a5b751a774a551b4537454a7b1a797b4ba74))).map Grid.toRows)
private def box13175_2_gram9_run0 : Option (Grid 12) := box13175_2_gram9_run0Rows.map Grid.ofRows
private theorem box13175_2_gram9_run0_eq : (box13175_2_gram3_right.bind (run row13175Orientation.signs 32 0x32103297219792a6a985a8759174a2512170978595b3a87387539743704340715174a35470545043407170545043a5b751a774a551b4537454a7b1a797b4ba74)) = box13175_2_gram9_run0 := by decide +kernel

private theorem box13175_2_gram9_run : box13175_2_gram3_right.bind (run row13175Orientation.signs 32 0x32103297219792a6a985a8759174a2512170978595b3a87387539743704340715174a35470545043407170545043a5b751a774a551b4537454a7b1a797b4ba74) = box13175_2_gram9_run0 :=
  box13175_2_gram9_run0_eq

def box13175_2_gram9 : Tree 12 := .close 32 0x32103297219792a6a985a8759174a2512170978595b3a87387539743704340715174a35470545043407170545043a5b751a774a551b4537454a7b1a797b4ba74
private theorem box13175_2_gram9_checked : box13175_2_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box13175_2_gram9_run (by decide +kernel)

def box13175_2_gram3 : Tree 12 := .split 2 0x84b34031 4 7 (-77213997558357) box13175_2_gram4 box13175_2_gram9
private theorem box13175_2_gram3_checked : box13175_2_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_2_gram3_run box13175_2_gram3_left_eq box13175_2_gram3_right_eq box13175_2_gram4_checked box13175_2_gram9_checked

private def box13175_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_2_gram2_right.bind (run row13175Orientation.signs 27 0x9342923142312130321042a721a792a6a2969231a94032402130a0b49143b04390434031324043104210b04140314310b19391434031))).map Grid.toRows)
private def box13175_2_gram10_run0 : Option (Grid 12) := box13175_2_gram10_run0Rows.map Grid.ofRows
private theorem box13175_2_gram10_run0_eq : (box13175_2_gram2_right.bind (run row13175Orientation.signs 27 0x9342923142312130321042a721a792a6a2969231a94032402130a0b49143b04390434031324043104210b04140314310b19391434031)) = box13175_2_gram10_run0 := by decide +kernel

private theorem box13175_2_gram10_run : box13175_2_gram2_right.bind (run row13175Orientation.signs 27 0x9342923142312130321042a721a792a6a2969231a94032402130a0b49143b04390434031324043104210b04140314310b19391434031) = box13175_2_gram10_run0 :=
  box13175_2_gram10_run0_eq

def box13175_2_gram10 : Tree 12 := .close 27 0x9342923142312130321042a721a792a6a2969231a94032402130a0b49143b04390434031324043104210b04140314310b19391434031
private theorem box13175_2_gram10_checked : box13175_2_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_2_gram10_run (by decide +kernel)

def box13175_2_gram2 : Tree 12 := .split 4 0x74a5ba7454b774a5 3 4 (84114984089279) box13175_2_gram3 box13175_2_gram10
private theorem box13175_2_gram2_checked : box13175_2_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_2_gram2_run box13175_2_gram2_left_eq box13175_2_gram2_right_eq box13175_2_gram3_checked box13175_2_gram10_checked

def box13175_2_gram0 : Tree 12 := .split 8 0x9083213043b993b853b842a6a2763270 4 7 (-116072246419036) box13175_2_gram1 box13175_2_gram2
private theorem box13175_2_gram0_checked : box13175_2_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_2_start = true :=
  Tree.checkToFrom_split_eq box13175_2_gram0_run box13175_2_gram0_left_eq box13175_2_gram0_right_eq box13175_2_gram1_checked box13175_2_gram2_checked

def box13175_2 : CoherenceTree 12 := .box box13175_2_gram0

theorem box13175_2_checked : box13175_2.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13175_2_gram0)
    box13175_2_start_eq box13175_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
