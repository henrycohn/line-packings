module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box29682_12_start : Option (Grid 12) := box29682_12_startRows.map Grid.ofRows
private theorem box29682_12_start_eq : (some (angleStart row29682Pattern row29682Cuts (208959985835573, 209329421742506))) = box29682_12_start := by decide +kernel

private def box29682_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_start.bind (run row29682Orientation.signs 8 0xb6a5a59695632130b7a9329795a3b092))).map Grid.toRows)
private def box29682_12_gram0_run0 : Option (Grid 12) := box29682_12_gram0_run0Rows.map Grid.ofRows
private theorem box29682_12_gram0_run0_eq : (box29682_12_start.bind (run row29682Orientation.signs 8 0xb6a5a59695632130b7a9329795a3b092)) = box29682_12_gram0_run0 := by decide +kernel

private theorem box29682_12_gram0_run : box29682_12_start.bind (run row29682Orientation.signs 8 0xb6a5a59695632130b7a9329795a3b092) = box29682_12_gram0_run0 :=
  box29682_12_gram0_run0_eq

private def box29682_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram0_run0 0 0 0 6 (104615401820546) false).map Grid.toRows)
private def box29682_12_gram0_left : Option (Grid 12) := box29682_12_gram0_leftRows.map Grid.ofRows
private theorem box29682_12_gram0_left_eq : splitChild? row29682Orientation.signs box29682_12_gram0_run0 0 0 0 6 (104615401820546) false = box29682_12_gram0_left := by decide +kernel

private def box29682_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram0_run0 0 0 0 6 (104615401820546) true).map Grid.toRows)
private def box29682_12_gram0_right : Option (Grid 12) := box29682_12_gram0_rightRows.map Grid.ofRows
private theorem box29682_12_gram0_right_eq : splitChild? row29682Orientation.signs box29682_12_gram0_run0 0 0 0 6 (104615401820546) true = box29682_12_gram0_right := by decide +kernel

private def box29682_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram0_left.bind (run row29682Orientation.signs 2 0xa470a063))).map Grid.toRows)
private def box29682_12_gram1_run0 : Option (Grid 12) := box29682_12_gram1_run0Rows.map Grid.ofRows
private theorem box29682_12_gram1_run0_eq : (box29682_12_gram0_left.bind (run row29682Orientation.signs 2 0xa470a063)) = box29682_12_gram1_run0 := by decide +kernel

private theorem box29682_12_gram1_run : box29682_12_gram0_left.bind (run row29682Orientation.signs 2 0xa470a063) = box29682_12_gram1_run0 :=
  box29682_12_gram1_run0_eq

private def box29682_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram1_run0 0 0 0 6 (68666460325610) false).map Grid.toRows)
private def box29682_12_gram1_left : Option (Grid 12) := box29682_12_gram1_leftRows.map Grid.ofRows
private theorem box29682_12_gram1_left_eq : splitChild? row29682Orientation.signs box29682_12_gram1_run0 0 0 0 6 (68666460325610) false = box29682_12_gram1_left := by decide +kernel

private def box29682_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram1_run0 0 0 0 6 (68666460325610) true).map Grid.toRows)
private def box29682_12_gram1_right : Option (Grid 12) := box29682_12_gram1_rightRows.map Grid.ofRows
private theorem box29682_12_gram1_right_eq : splitChild? row29682Orientation.signs box29682_12_gram1_run0 0 0 0 6 (68666460325610) true = box29682_12_gram1_right := by decide +kernel

private def box29682_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130))).map Grid.toRows)
private def box29682_12_gram2_run0 : Option (Grid 12) := box29682_12_gram2_run0Rows.map Grid.ofRows
private theorem box29682_12_gram2_run0_eq : (box29682_12_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130)) = box29682_12_gram2_run0 := by decide +kernel

private theorem box29682_12_gram2_run : box29682_12_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130) = box29682_12_gram2_run0 :=
  box29682_12_gram2_run0_eq

def box29682_12_gram2 : Tree 12 := .close 8 0x1082807280627062872176a021606130
private theorem box29682_12_gram2_checked : box29682_12_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box29682_12_gram2_run (by decide +kernel)

private def box29682_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram1_right.bind (run row29682Orientation.signs 32 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092836197a0a470213076203210b0a57062429176a094a02130321050a99486a276a09390638392987276a087602130321064a790a6a063506376a0216061307620))).map Grid.toRows)
private def box29682_12_gram3_run0 : Option (Grid 12) := box29682_12_gram3_run0Rows.map Grid.ofRows
private theorem box29682_12_gram3_run0_eq : (box29682_12_gram1_right.bind (run row29682Orientation.signs 32 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092836197a0a470213076203210b0a57062429176a094a02130321050a99486a276a09390638392987276a087602130321064a790a6a063506376a0216061307620)) = box29682_12_gram3_run0 := by decide +kernel

private def box29682_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram3_run0.bind (run row29682Orientation.signs 32 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092))).map Grid.toRows)
private def box29682_12_gram3_run32 : Option (Grid 12) := box29682_12_gram3_run32Rows.map Grid.ofRows
private theorem box29682_12_gram3_run32_eq : (box29682_12_gram3_run0.bind (run row29682Orientation.signs 32 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092)) = box29682_12_gram3_run32 := by decide +kernel

private def box29682_12_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram3_run32.bind (run row29682Orientation.signs 5 0x618586728742429783a6))).map Grid.toRows)
private def box29682_12_gram3_run64 : Option (Grid 12) := box29682_12_gram3_run64Rows.map Grid.ofRows
private theorem box29682_12_gram3_run64_eq : (box29682_12_gram3_run32.bind (run row29682Orientation.signs 5 0x618586728742429783a6)) = box29682_12_gram3_run64 := by decide +kernel

private theorem box29682_12_gram3_run : box29682_12_gram1_right.bind (run row29682Orientation.signs 69 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092836197a0a470213076203210b0a57062429176a094a02130321050a99486a276a09390638392987276a087602130321064a790a6a063506376a0216061307620) = box29682_12_gram3_run64 :=
  run_from_eq row29682Orientation.signs 32 37 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092836197a0a470213076203210b0a57062429176a094a02130321050a99486a276a09390638392987276a087602130321064a790a6a063506376a0216061307620 box29682_12_gram3_run0_eq (run_from_eq row29682Orientation.signs 32 5 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092 box29682_12_gram3_run32_eq (box29682_12_gram3_run64_eq))

private def box29682_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram3_run64 0 0 0 6 (86640931073078) false).map Grid.toRows)
private def box29682_12_gram3_left : Option (Grid 12) := box29682_12_gram3_leftRows.map Grid.ofRows
private theorem box29682_12_gram3_left_eq : splitChild? row29682Orientation.signs box29682_12_gram3_run64 0 0 0 6 (86640931073078) false = box29682_12_gram3_left := by decide +kernel

private def box29682_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram3_run64 0 0 0 6 (86640931073078) true).map Grid.toRows)
private def box29682_12_gram3_right : Option (Grid 12) := box29682_12_gram3_rightRows.map Grid.ofRows
private theorem box29682_12_gram3_right_eq : splitChild? row29682Orientation.signs box29682_12_gram3_run64 0 0 0 6 (86640931073078) true = box29682_12_gram3_right := by decide +kernel

private def box29682_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram3_left.bind (run row29682Orientation.signs 19 0x706476a3738270824082807260727362706283618061645176a064a054a03260816061307620))).map Grid.toRows)
private def box29682_12_gram4_run0 : Option (Grid 12) := box29682_12_gram4_run0Rows.map Grid.ofRows
private theorem box29682_12_gram4_run0_eq : (box29682_12_gram3_left.bind (run row29682Orientation.signs 19 0x706476a3738270824082807260727362706283618061645176a064a054a03260816061307620)) = box29682_12_gram4_run0 := by decide +kernel

private theorem box29682_12_gram4_run : box29682_12_gram3_left.bind (run row29682Orientation.signs 19 0x706476a3738270824082807260727362706283618061645176a064a054a03260816061307620) = box29682_12_gram4_run0 :=
  box29682_12_gram4_run0_eq

def box29682_12_gram4 : Tree 12 := .close 19 0x706476a3738270824082807260727362706283618061645176a064a054a03260816061307620
private theorem box29682_12_gram4_checked : box29682_12_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box29682_12_gram4_run (by decide +kernel)

private def box29682_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram3_right.bind (run row29682Orientation.signs 32 0xb097b0a5ba84b784a8637082a872a581b451803197a054a0a470a46085bab1a883a6a185b165a093a863a263a16390635063a8728672836150614061645176a064a054a0a260326081606130))).map Grid.toRows)
private def box29682_12_gram5_run0 : Option (Grid 12) := box29682_12_gram5_run0Rows.map Grid.ofRows
private theorem box29682_12_gram5_run0_eq : (box29682_12_gram3_right.bind (run row29682Orientation.signs 32 0xb097b0a5ba84b784a8637082a872a581b451803197a054a0a470a46085bab1a883a6a185b165a093a863a263a16390635063a8728672836150614061645176a064a054a0a260326081606130)) = box29682_12_gram5_run0 := by decide +kernel

private def box29682_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram5_run0.bind (run row29682Orientation.signs 6 0xb097b0a5ba84b784a8637082))).map Grid.toRows)
private def box29682_12_gram5_run32 : Option (Grid 12) := box29682_12_gram5_run32Rows.map Grid.ofRows
private theorem box29682_12_gram5_run32_eq : (box29682_12_gram5_run0.bind (run row29682Orientation.signs 6 0xb097b0a5ba84b784a8637082)) = box29682_12_gram5_run32 := by decide +kernel

private theorem box29682_12_gram5_run : box29682_12_gram3_right.bind (run row29682Orientation.signs 38 0xb097b0a5ba84b784a8637082a872a581b451803197a054a0a470a46085bab1a883a6a185b165a093a863a263a16390635063a8728672836150614061645176a064a054a0a260326081606130) = box29682_12_gram5_run32 :=
  run_from_eq row29682Orientation.signs 32 6 0xb097b0a5ba84b784a8637082a872a581b451803197a054a0a470a46085bab1a883a6a185b165a093a863a263a16390635063a8728672836150614061645176a064a054a0a260326081606130 box29682_12_gram5_run0_eq (box29682_12_gram5_run32_eq)

def box29682_12_gram5 : Tree 12 := .close 38 0xb097b0a5ba84b784a8637082a872a581b451803197a054a0a470a46085bab1a883a6a185b165a093a863a263a16390635063a8728672836150614061645176a064a054a0a260326081606130
private theorem box29682_12_gram5_checked : box29682_12_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box29682_12_gram5_run (by decide +kernel)

def box29682_12_gram3 : Tree 12 := .split 69 0x618586728742429783a685ba94b898a6a863a8728672b4a0a8608360816087408320a263b082a8728672807287423210429794b898b280929872b4a0876092a6b2a58563a2635263b092836197a0a470213076203210b0a57062429176a094a02130321050a99486a276a09390638392987276a087602130321064a790a6a063506376a0216061307620 0 6 (86640931073078) box29682_12_gram4 box29682_12_gram5
private theorem box29682_12_gram3_checked : box29682_12_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box29682_12_gram3_run box29682_12_gram3_left_eq box29682_12_gram3_right_eq box29682_12_gram4_checked box29682_12_gram5_checked

def box29682_12_gram1 : Tree 12 := .split 2 0xa470a063 0 6 (68666460325610) box29682_12_gram2 box29682_12_gram3
private theorem box29682_12_gram1_checked : box29682_12_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box29682_12_gram1_run box29682_12_gram1_left_eq box29682_12_gram1_right_eq box29682_12_gram2_checked box29682_12_gram3_checked

private def box29682_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063))).map Grid.toRows)
private def box29682_12_gram6_run0 : Option (Grid 12) := box29682_12_gram6_run0Rows.map Grid.ofRows
private theorem box29682_12_gram6_run0_eq : (box29682_12_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063)) = box29682_12_gram6_run0 := by decide +kernel

private theorem box29682_12_gram6_run : box29682_12_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063) = box29682_12_gram6_run0 :=
  box29682_12_gram6_run0_eq

private def box29682_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram6_run0 0 0 0 6 (134447121778155) false).map Grid.toRows)
private def box29682_12_gram6_left : Option (Grid 12) := box29682_12_gram6_leftRows.map Grid.ofRows
private theorem box29682_12_gram6_left_eq : splitChild? row29682Orientation.signs box29682_12_gram6_run0 0 0 0 6 (134447121778155) false = box29682_12_gram6_left := by decide +kernel

private def box29682_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram6_run0 0 0 0 6 (134447121778155) true).map Grid.toRows)
private def box29682_12_gram6_right : Option (Grid 12) := box29682_12_gram6_rightRows.map Grid.ofRows
private theorem box29682_12_gram6_right_eq : splitChild? row29682Orientation.signs box29682_12_gram6_run0 0 0 0 6 (134447121778155) true = box29682_12_gram6_right := by decide +kernel

private theorem box29682_12_gram7_run : box29682_12_gram6_left.bind (run row29682Orientation.signs 0 0x0) = box29682_12_gram6_left :=
  run_from_zero row29682Orientation.signs 0 box29682_12_gram6_left

private def box29682_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram6_left 0 0 0 6 (119531261799350) false).map Grid.toRows)
private def box29682_12_gram7_left : Option (Grid 12) := box29682_12_gram7_leftRows.map Grid.ofRows
private theorem box29682_12_gram7_left_eq : splitChild? row29682Orientation.signs box29682_12_gram6_left 0 0 0 6 (119531261799350) false = box29682_12_gram7_left := by decide +kernel

private def box29682_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram6_left 0 0 0 6 (119531261799350) true).map Grid.toRows)
private def box29682_12_gram7_right : Option (Grid 12) := box29682_12_gram7_rightRows.map Grid.ofRows
private theorem box29682_12_gram7_right_eq : splitChild? row29682Orientation.signs box29682_12_gram6_left 0 0 0 6 (119531261799350) true = box29682_12_gram7_right := by decide +kernel

private def box29682_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram7_left.bind (run row29682Orientation.signs 6 0x7192a03191a3a16321606130))).map Grid.toRows)
private def box29682_12_gram8_run0 : Option (Grid 12) := box29682_12_gram8_run0Rows.map Grid.ofRows
private theorem box29682_12_gram8_run0_eq : (box29682_12_gram7_left.bind (run row29682Orientation.signs 6 0x7192a03191a3a16321606130)) = box29682_12_gram8_run0 := by decide +kernel

private theorem box29682_12_gram8_run : box29682_12_gram7_left.bind (run row29682Orientation.signs 6 0x7192a03191a3a16321606130) = box29682_12_gram8_run0 :=
  box29682_12_gram8_run0_eq

private def box29682_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram8_run0 0 0 0 6 (112073331809948) false).map Grid.toRows)
private def box29682_12_gram8_left : Option (Grid 12) := box29682_12_gram8_leftRows.map Grid.ofRows
private theorem box29682_12_gram8_left_eq : splitChild? row29682Orientation.signs box29682_12_gram8_run0 0 0 0 6 (112073331809948) false = box29682_12_gram8_left := by decide +kernel

private def box29682_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_12_gram8_run0 0 0 0 6 (112073331809948) true).map Grid.toRows)
private def box29682_12_gram8_right : Option (Grid 12) := box29682_12_gram8_rightRows.map Grid.ofRows
private theorem box29682_12_gram8_right_eq : splitChild? row29682Orientation.signs box29682_12_gram8_run0 0 0 0 6 (112073331809948) true = box29682_12_gram8_right := by decide +kernel

private def box29682_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram8_left.bind (run row29682Orientation.signs 17 0xb7848791b7a097a0b4a0ba90a470b0a5a06390638192719290615061982121606130))).map Grid.toRows)
private def box29682_12_gram9_run0 : Option (Grid 12) := box29682_12_gram9_run0Rows.map Grid.ofRows
private theorem box29682_12_gram9_run0_eq : (box29682_12_gram8_left.bind (run row29682Orientation.signs 17 0xb7848791b7a097a0b4a0ba90a470b0a5a06390638192719290615061982121606130)) = box29682_12_gram9_run0 := by decide +kernel

private theorem box29682_12_gram9_run : box29682_12_gram8_left.bind (run row29682Orientation.signs 17 0xb7848791b7a097a0b4a0ba90a470b0a5a06390638192719290615061982121606130) = box29682_12_gram9_run0 :=
  box29682_12_gram9_run0_eq

def box29682_12_gram9 : Tree 12 := .close 17 0xb7848791b7a097a0b4a0ba90a470b0a5a06390638192719290615061982121606130
private theorem box29682_12_gram9_checked : box29682_12_gram9.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box29682_12_gram9_run (by decide +kernel)

private def box29682_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram8_right.bind (run row29682Orientation.signs 32 0x32b8b2a783a6b3a5b784a2638392a87298728791a821b4a0b790a4703260b0a5b065817491a3a263a163506371927062a2919861836132615061872176a021606130))).map Grid.toRows)
private def box29682_12_gram10_run0 : Option (Grid 12) := box29682_12_gram10_run0Rows.map Grid.ofRows
private theorem box29682_12_gram10_run0_eq : (box29682_12_gram8_right.bind (run row29682Orientation.signs 32 0x32b8b2a783a6b3a5b784a2638392a87298728791a821b4a0b790a4703260b0a5b065817491a3a263a163506371927062a2919861836132615061872176a021606130)) = box29682_12_gram10_run0 := by decide +kernel

private def box29682_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram10_run0.bind (run row29682Orientation.signs 1 0x32b8))).map Grid.toRows)
private def box29682_12_gram10_run32 : Option (Grid 12) := box29682_12_gram10_run32Rows.map Grid.ofRows
private theorem box29682_12_gram10_run32_eq : (box29682_12_gram10_run0.bind (run row29682Orientation.signs 1 0x32b8)) = box29682_12_gram10_run32 := by decide +kernel

private theorem box29682_12_gram10_run : box29682_12_gram8_right.bind (run row29682Orientation.signs 33 0x32b8b2a783a6b3a5b784a2638392a87298728791a821b4a0b790a4703260b0a5b065817491a3a263a163506371927062a2919861836132615061872176a021606130) = box29682_12_gram10_run32 :=
  run_from_eq row29682Orientation.signs 32 1 0x32b8b2a783a6b3a5b784a2638392a87298728791a821b4a0b790a4703260b0a5b065817491a3a263a163506371927062a2919861836132615061872176a021606130 box29682_12_gram10_run0_eq (box29682_12_gram10_run32_eq)

def box29682_12_gram10 : Tree 12 := .close 33 0x32b8b2a783a6b3a5b784a2638392a87298728791a821b4a0b790a4703260b0a5b065817491a3a263a163506371927062a2919861836132615061872176a021606130
private theorem box29682_12_gram10_checked : box29682_12_gram10.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box29682_12_gram10_run (by decide +kernel)

def box29682_12_gram8 : Tree 12 := .split 6 0x7192a03191a3a16321606130 0 6 (112073331809948) box29682_12_gram9 box29682_12_gram10
private theorem box29682_12_gram8_checked : box29682_12_gram8.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box29682_12_gram8_run box29682_12_gram8_left_eq box29682_12_gram8_right_eq box29682_12_gram9_checked box29682_12_gram10_checked

private def box29682_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram7_right.bind (run row29682Orientation.signs 32 0x92b8b297b78498728742b4a04297b097b784429194b0b4a0a4709470b097b784a031872194b0b4a0b7907190a470b06591a3a163a06390635063706276a06130))).map Grid.toRows)
private def box29682_12_gram11_run0 : Option (Grid 12) := box29682_12_gram11_run0Rows.map Grid.ofRows
private theorem box29682_12_gram11_run0_eq : (box29682_12_gram7_right.bind (run row29682Orientation.signs 32 0x92b8b297b78498728742b4a04297b097b784429194b0b4a0a4709470b097b784a031872194b0b4a0b7907190a470b06591a3a163a06390635063706276a06130)) = box29682_12_gram11_run0 := by decide +kernel

private theorem box29682_12_gram11_run : box29682_12_gram7_right.bind (run row29682Orientation.signs 32 0x92b8b297b78498728742b4a04297b097b784429194b0b4a0a4709470b097b784a031872194b0b4a0b7907190a470b06591a3a163a06390635063706276a06130) = box29682_12_gram11_run0 :=
  box29682_12_gram11_run0_eq

def box29682_12_gram11 : Tree 12 := .close 32 0x92b8b297b78498728742b4a04297b097b784429194b0b4a0a4709470b097b784a031872194b0b4a0b7907190a470b06591a3a163a06390635063706276a06130
private theorem box29682_12_gram11_checked : box29682_12_gram11.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box29682_12_gram11_run (by decide +kernel)

def box29682_12_gram7 : Tree 12 := .split 0 0x0 0 6 (119531261799350) box29682_12_gram8 box29682_12_gram11
private theorem box29682_12_gram7_checked : box29682_12_gram7.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box29682_12_gram7_run box29682_12_gram7_left_eq box29682_12_gram7_right_eq box29682_12_gram8_checked box29682_12_gram11_checked

private def box29682_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_12_gram6_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_12_gram12_run0 : Option (Grid 12) := box29682_12_gram12_run0Rows.map Grid.ofRows
private theorem box29682_12_gram12_run0_eq : (box29682_12_gram6_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_12_gram12_run0 := by decide +kernel

private theorem box29682_12_gram12_run : box29682_12_gram6_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_12_gram12_run0 :=
  box29682_12_gram12_run0_eq

def box29682_12_gram12 : Tree 12 := .close 1 0x6130
private theorem box29682_12_gram12_checked : box29682_12_gram12.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box29682_12_gram12_run (by decide +kernel)

def box29682_12_gram6 : Tree 12 := .split 3 0xa19090635063 0 6 (134447121778155) box29682_12_gram7 box29682_12_gram12
private theorem box29682_12_gram6_checked : box29682_12_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_12_gram6_run box29682_12_gram6_left_eq box29682_12_gram6_right_eq box29682_12_gram7_checked box29682_12_gram12_checked

def box29682_12_gram0 : Tree 12 := .split 8 0xb6a5a59695632130b7a9329795a3b092 0 6 (104615401820546) box29682_12_gram1 box29682_12_gram6
private theorem box29682_12_gram0_checked : box29682_12_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_12_start = true :=
  Tree.checkToFrom_split_eq box29682_12_gram0_run box29682_12_gram0_left_eq box29682_12_gram0_right_eq box29682_12_gram1_checked box29682_12_gram6_checked

def box29682_12 : CoherenceTree 12 := .box box29682_12_gram0

theorem box29682_12_checked : box29682_12.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29682_12_gram0)
    box29682_12_start_eq box29682_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
