module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12717_8_start : Option (Grid 12) := box12717_8_startRows.map Grid.ofRows
private theorem box12717_8_start_eq : (some (angleStart row12717Pattern row12717Cuts (206743370393976, 207112806300908))) = box12717_8_start := by decide +kernel

private def box12717_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_start.bind (run row12717Orientation.signs 14 0x5398b3849843213032104398b493984395432130321061a743955394))).map Grid.toRows)
private def box12717_8_gram0_run0 : Option (Grid 12) := box12717_8_gram0_run0Rows.map Grid.ofRows
private theorem box12717_8_gram0_run0_eq : (box12717_8_start.bind (run row12717Orientation.signs 14 0x5398b3849843213032104398b493984395432130321061a743955394)) = box12717_8_gram0_run0 := by decide +kernel

private theorem box12717_8_gram0_run : box12717_8_start.bind (run row12717Orientation.signs 14 0x5398b3849843213032104398b493984395432130321061a743955394) = box12717_8_gram0_run0 :=
  box12717_8_gram0_run0_eq

private def box12717_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram0_run0 0 0 3 10 (-116833522949415) false).map Grid.toRows)
private def box12717_8_gram0_left : Option (Grid 12) := box12717_8_gram0_leftRows.map Grid.ofRows
private theorem box12717_8_gram0_left_eq : splitChild? row12717Orientation.signs box12717_8_gram0_run0 0 0 3 10 (-116833522949415) false = box12717_8_gram0_left := by decide +kernel

private def box12717_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram0_run0 0 0 3 10 (-116833522949415) true).map Grid.toRows)
private def box12717_8_gram0_right : Option (Grid 12) := box12717_8_gram0_rightRows.map Grid.ofRows
private theorem box12717_8_gram0_right_eq : splitChild? row12717Orientation.signs box12717_8_gram0_run0 0 0 3 10 (-116833522949415) true = box12717_8_gram0_right := by decide +kernel

private def box12717_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram0_left.bind (run row12717Orientation.signs 2 0xa954a943))).map Grid.toRows)
private def box12717_8_gram1_run0 : Option (Grid 12) := box12717_8_gram1_run0Rows.map Grid.ofRows
private theorem box12717_8_gram1_run0_eq : (box12717_8_gram0_left.bind (run row12717Orientation.signs 2 0xa954a943)) = box12717_8_gram1_run0 := by decide +kernel

private theorem box12717_8_gram1_run : box12717_8_gram0_left.bind (run row12717Orientation.signs 2 0xa954a943) = box12717_8_gram1_run0 :=
  box12717_8_gram1_run0_eq

private def box12717_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram1_run0 0 0 3 10 (-161973164625162) false).map Grid.toRows)
private def box12717_8_gram1_left : Option (Grid 12) := box12717_8_gram1_leftRows.map Grid.ofRows
private theorem box12717_8_gram1_left_eq : splitChild? row12717Orientation.signs box12717_8_gram1_run0 0 0 3 10 (-161973164625162) false = box12717_8_gram1_left := by decide +kernel

private def box12717_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram1_run0 0 0 3 10 (-161973164625162) true).map Grid.toRows)
private def box12717_8_gram1_right : Option (Grid 12) := box12717_8_gram1_rightRows.map Grid.ofRows
private theorem box12717_8_gram1_right_eq : splitChild? row12717Orientation.signs box12717_8_gram1_run0 0 0 3 10 (-161973164625162) true = box12717_8_gram1_right := by decide +kernel

private def box12717_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram1_left.bind (run row12717Orientation.signs 32 0x539891a7a194a954718398439543814343a1539891a7a194a9549843954343a1539891a7a19491a7a194a9549843954343a1539891a7a19491a7a194a954817395439143539891a787a3a843984343a1))).map Grid.toRows)
private def box12717_8_gram2_run0 : Option (Grid 12) := box12717_8_gram2_run0Rows.map Grid.ofRows
private theorem box12717_8_gram2_run0_eq : (box12717_8_gram1_left.bind (run row12717Orientation.signs 32 0x539891a7a194a954718398439543814343a1539891a7a194a9549843954343a1539891a7a19491a7a194a9549843954343a1539891a7a19491a7a194a954817395439143539891a787a3a843984343a1)) = box12717_8_gram2_run0 := by decide +kernel

private def box12717_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram2_run0.bind (run row12717Orientation.signs 8 0x539891a7a194a9547183984395438143))).map Grid.toRows)
private def box12717_8_gram2_run32 : Option (Grid 12) := box12717_8_gram2_run32Rows.map Grid.ofRows
private theorem box12717_8_gram2_run32_eq : (box12717_8_gram2_run0.bind (run row12717Orientation.signs 8 0x539891a7a194a9547183984395438143)) = box12717_8_gram2_run32 := by decide +kernel

private theorem box12717_8_gram2_run : box12717_8_gram1_left.bind (run row12717Orientation.signs 40 0x539891a7a194a954718398439543814343a1539891a7a194a9549843954343a1539891a7a19491a7a194a9549843954343a1539891a7a19491a7a194a954817395439143539891a787a3a843984343a1) = box12717_8_gram2_run32 :=
  run_from_eq row12717Orientation.signs 32 8 0x539891a7a194a954718398439543814343a1539891a7a194a9549843954343a1539891a7a19491a7a194a9549843954343a1539891a7a19491a7a194a954817395439143539891a787a3a843984343a1 box12717_8_gram2_run0_eq (box12717_8_gram2_run32_eq)

private def box12717_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram2_run32 0 0 3 4 (48622884190192) false).map Grid.toRows)
private def box12717_8_gram2_left : Option (Grid 12) := box12717_8_gram2_leftRows.map Grid.ofRows
private theorem box12717_8_gram2_left_eq : splitChild? row12717Orientation.signs box12717_8_gram2_run32 0 0 3 4 (48622884190192) false = box12717_8_gram2_left := by decide +kernel

private def box12717_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram2_run32 0 0 3 4 (48622884190192) true).map Grid.toRows)
private def box12717_8_gram2_right : Option (Grid 12) := box12717_8_gram2_rightRows.map Grid.ofRows
private theorem box12717_8_gram2_right_eq : splitChild? row12717Orientation.signs box12717_8_gram2_run32 0 0 3 4 (48622884190192) true = box12717_8_gram2_right := by decide +kernel

private def box12717_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram2_left.bind (run row12717Orientation.signs 32 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194a954954360a296a160a161207498539891a7a194a954a073954360a270818731b498539891a761a7a194a9547183a0739843954391438143a043708187314031))).map Grid.toRows)
private def box12717_8_gram3_run0 : Option (Grid 12) := box12717_8_gram3_run0Rows.map Grid.ofRows
private theorem box12717_8_gram3_run0_eq : (box12717_8_gram2_left.bind (run row12717Orientation.signs 32 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194a954954360a296a160a161207498539891a7a194a954a073954360a270818731b498539891a761a7a194a9547183a0739843954391438143a043708187314031)) = box12717_8_gram3_run0 := by decide +kernel

private def box12717_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram3_run0.bind (run row12717Orientation.signs 21 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194))).map Grid.toRows)
private def box12717_8_gram3_run32 : Option (Grid 12) := box12717_8_gram3_run32Rows.map Grid.ofRows
private theorem box12717_8_gram3_run32_eq : (box12717_8_gram3_run0.bind (run row12717Orientation.signs 21 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194)) = box12717_8_gram3_run32 := by decide +kernel

private theorem box12717_8_gram3_run : box12717_8_gram2_left.bind (run row12717Orientation.signs 53 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194a954954360a296a160a161207498539891a7a194a954a073954360a270818731b498539891a761a7a194a9547183a0739843954391438143a043708187314031) = box12717_8_gram3_run32 :=
  run_from_eq row12717Orientation.signs 32 21 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194a954954360a296a160a161207498539891a7a194a954a073954360a270818731b498539891a761a7a194a9547183a0739843954391438143a043708187314031 box12717_8_gram3_run0_eq (box12717_8_gram3_run32_eq)

def box12717_8_gram3 : Tree 12 := .close 53 0x93849864936464939643864363a186916430604361a263a160a1647161a021306120321064b921a6a194a954954360a296a160a161207498539891a7a194a954a073954360a270818731b498539891a761a7a194a9547183a0739843954391438143a043708187314031
private theorem box12717_8_gram3_checked : box12717_8_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_8_gram3_run (by decide +kernel)

private def box12717_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram2_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_8_gram4_run0 : Option (Grid 12) := box12717_8_gram4_run0Rows.map Grid.ofRows
private theorem box12717_8_gram4_run0_eq : (box12717_8_gram2_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_8_gram4_run0 := by decide +kernel

private theorem box12717_8_gram4_run : box12717_8_gram2_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_8_gram4_run0 :=
  box12717_8_gram4_run0_eq

def box12717_8_gram4 : Tree 12 := .close 1 0x9341
private theorem box12717_8_gram4_checked : box12717_8_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12717_8_gram4_run (by decide +kernel)

def box12717_8_gram2 : Tree 12 := .split 40 0x539891a7a194a954718398439543814343a1539891a7a194a9549843954343a1539891a7a19491a7a194a9549843954343a1539891a7a19491a7a194a954817395439143539891a787a3a843984343a1 3 4 (48622884190192) box12717_8_gram3 box12717_8_gram4
private theorem box12717_8_gram2_checked : box12717_8_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_8_gram2_run box12717_8_gram2_left_eq box12717_8_gram2_right_eq box12717_8_gram3_checked box12717_8_gram4_checked

private def box12717_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram1_right.bind (run row12717Orientation.signs 4 0x914393a763a791a7))).map Grid.toRows)
private def box12717_8_gram5_run0 : Option (Grid 12) := box12717_8_gram5_run0Rows.map Grid.ofRows
private theorem box12717_8_gram5_run0_eq : (box12717_8_gram1_right.bind (run row12717Orientation.signs 4 0x914393a763a791a7)) = box12717_8_gram5_run0 := by decide +kernel

private theorem box12717_8_gram5_run : box12717_8_gram1_right.bind (run row12717Orientation.signs 4 0x914393a763a791a7) = box12717_8_gram5_run0 :=
  box12717_8_gram5_run0_eq

private def box12717_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram5_run0 0 0 3 4 (55743935443884) false).map Grid.toRows)
private def box12717_8_gram5_left : Option (Grid 12) := box12717_8_gram5_leftRows.map Grid.ofRows
private theorem box12717_8_gram5_left_eq : splitChild? row12717Orientation.signs box12717_8_gram5_run0 0 0 3 4 (55743935443884) false = box12717_8_gram5_left := by decide +kernel

private def box12717_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram5_run0 0 0 3 4 (55743935443884) true).map Grid.toRows)
private def box12717_8_gram5_right : Option (Grid 12) := box12717_8_gram5_rightRows.map Grid.ofRows
private theorem box12717_8_gram5_right_eq : splitChild? row12717Orientation.signs box12717_8_gram5_run0 0 0 3 4 (55743935443884) true = box12717_8_gram5_right := by decide +kernel

private def box12717_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram5_left.bind (run row12717Orientation.signs 19 0x312032a621a663848691643161a0612060a2a05481935093a073709391438143904390314031))).map Grid.toRows)
private def box12717_8_gram6_run0 : Option (Grid 12) := box12717_8_gram6_run0Rows.map Grid.ofRows
private theorem box12717_8_gram6_run0_eq : (box12717_8_gram5_left.bind (run row12717Orientation.signs 19 0x312032a621a663848691643161a0612060a2a05481935093a073709391438143904390314031)) = box12717_8_gram6_run0 := by decide +kernel

private theorem box12717_8_gram6_run : box12717_8_gram5_left.bind (run row12717Orientation.signs 19 0x312032a621a663848691643161a0612060a2a05481935093a073709391438143904390314031) = box12717_8_gram6_run0 :=
  box12717_8_gram6_run0_eq

def box12717_8_gram6 : Tree 12 := .close 19 0x312032a621a663848691643161a0612060a2a05481935093a073709391438143904390314031
private theorem box12717_8_gram6_checked : box12717_8_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12717_8_gram6_run (by decide +kernel)

private def box12717_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram5_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_8_gram7_run0 : Option (Grid 12) := box12717_8_gram7_run0Rows.map Grid.ofRows
private theorem box12717_8_gram7_run0_eq : (box12717_8_gram5_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_8_gram7_run0 := by decide +kernel

private theorem box12717_8_gram7_run : box12717_8_gram5_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_8_gram7_run0 :=
  box12717_8_gram7_run0_eq

def box12717_8_gram7 : Tree 12 := .close 1 0x9341
private theorem box12717_8_gram7_checked : box12717_8_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12717_8_gram7_run (by decide +kernel)

def box12717_8_gram5 : Tree 12 := .split 4 0x914393a763a791a7 3 4 (55743935443884) box12717_8_gram6 box12717_8_gram7
private theorem box12717_8_gram5_checked : box12717_8_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_8_gram5_run box12717_8_gram5_left_eq box12717_8_gram5_right_eq box12717_8_gram6_checked box12717_8_gram7_checked

def box12717_8_gram1 : Tree 12 := .split 2 0xa954a943 3 10 (-161973164625162) box12717_8_gram2 box12717_8_gram5
private theorem box12717_8_gram1_checked : box12717_8_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_8_gram1_run box12717_8_gram1_left_eq box12717_8_gram1_right_eq box12717_8_gram2_checked box12717_8_gram5_checked

private def box12717_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram0_right.bind (run row12717Orientation.signs 2 0x63a7a953))).map Grid.toRows)
private def box12717_8_gram8_run0 : Option (Grid 12) := box12717_8_gram8_run0Rows.map Grid.ofRows
private theorem box12717_8_gram8_run0_eq : (box12717_8_gram0_right.bind (run row12717Orientation.signs 2 0x63a7a953)) = box12717_8_gram8_run0 := by decide +kernel

private theorem box12717_8_gram8_run : box12717_8_gram0_right.bind (run row12717Orientation.signs 2 0x63a7a953) = box12717_8_gram8_run0 :=
  box12717_8_gram8_run0_eq

private def box12717_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram8_run0 0 0 3 10 (-76151607090979) false).map Grid.toRows)
private def box12717_8_gram8_left : Option (Grid 12) := box12717_8_gram8_leftRows.map Grid.ofRows
private theorem box12717_8_gram8_left_eq : splitChild? row12717Orientation.signs box12717_8_gram8_run0 0 0 3 10 (-76151607090979) false = box12717_8_gram8_left := by decide +kernel

private def box12717_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_8_gram8_run0 0 0 3 10 (-76151607090979) true).map Grid.toRows)
private def box12717_8_gram8_right : Option (Grid 12) := box12717_8_gram8_rightRows.map Grid.ofRows
private theorem box12717_8_gram8_right_eq : splitChild? row12717Orientation.signs box12717_8_gram8_run0 0 0 3 10 (-76151607090979) true = box12717_8_gram8_right := by decide +kernel

private def box12717_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram8_left.bind (run row12717Orientation.signs 16 0x934191a743a55394a194a95495439143539891a743a55394a9549843954343a5))).map Grid.toRows)
private def box12717_8_gram9_run0 : Option (Grid 12) := box12717_8_gram9_run0Rows.map Grid.ofRows
private theorem box12717_8_gram9_run0_eq : (box12717_8_gram8_left.bind (run row12717Orientation.signs 16 0x934191a743a55394a194a95495439143539891a743a55394a9549843954343a5)) = box12717_8_gram9_run0 := by decide +kernel

private theorem box12717_8_gram9_run : box12717_8_gram8_left.bind (run row12717Orientation.signs 16 0x934191a743a55394a194a95495439143539891a743a55394a9549843954343a5) = box12717_8_gram9_run0 :=
  box12717_8_gram9_run0_eq

def box12717_8_gram9 : Tree 12 := .close 16 0x934191a743a55394a194a95495439143539891a743a55394a9549843954343a5
private theorem box12717_8_gram9_checked : box12717_8_gram9.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box12717_8_gram9_run (by decide +kernel)

private def box12717_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_8_gram8_right.bind (run row12717Orientation.signs 3 0xb06363a232a1))).map Grid.toRows)
private def box12717_8_gram10_run0 : Option (Grid 12) := box12717_8_gram10_run0Rows.map Grid.ofRows
private theorem box12717_8_gram10_run0_eq : (box12717_8_gram8_right.bind (run row12717Orientation.signs 3 0xb06363a232a1)) = box12717_8_gram10_run0 := by decide +kernel

private theorem box12717_8_gram10_run : box12717_8_gram8_right.bind (run row12717Orientation.signs 3 0xb06363a232a1) = box12717_8_gram10_run0 :=
  box12717_8_gram10_run0_eq

def box12717_8_gram10 : Tree 12 := .close 3 0xb06363a232a1
private theorem box12717_8_gram10_checked : box12717_8_gram10.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box12717_8_gram10_run (by decide +kernel)

def box12717_8_gram8 : Tree 12 := .split 2 0x63a7a953 3 10 (-76151607090979) box12717_8_gram9 box12717_8_gram10
private theorem box12717_8_gram8_checked : box12717_8_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12717_8_gram8_run box12717_8_gram8_left_eq box12717_8_gram8_right_eq box12717_8_gram9_checked box12717_8_gram10_checked

def box12717_8_gram0 : Tree 12 := .split 14 0x5398b3849843213032104398b493984395432130321061a743955394 3 10 (-116833522949415) box12717_8_gram1 box12717_8_gram8
private theorem box12717_8_gram0_checked : box12717_8_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_8_start = true :=
  Tree.checkToFrom_split_eq box12717_8_gram0_run box12717_8_gram0_left_eq box12717_8_gram0_right_eq box12717_8_gram1_checked box12717_8_gram8_checked

def box12717_8 : CoherenceTree 12 := .box box12717_8_gram0

theorem box12717_8_checked : box12717_8.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12717_8_gram0)
    box12717_8_start_eq box12717_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
