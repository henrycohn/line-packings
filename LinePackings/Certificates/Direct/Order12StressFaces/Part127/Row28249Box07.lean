module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box28249_7_start : Option (Grid 12) := box28249_7_startRows.map Grid.ofRows
private theorem box28249_7_start_eq : (some (angleStart row28249Pattern row28249Cuts (206373934487043, 206743370393976))) = box28249_7_start := by decide +kernel

private def box28249_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230))).map Grid.toRows)
private def box28249_7_gram0_run0 : Option (Grid 12) := box28249_7_gram0_run0Rows.map Grid.ofRows
private theorem box28249_7_gram0_run0_eq : (box28249_7_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230)) = box28249_7_gram0_run0 := by decide +kernel

private theorem box28249_7_gram0_run : box28249_7_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230) = box28249_7_gram0_run0 :=
  box28249_7_gram0_run0_eq

private def box28249_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram0_run0 0 0 0 10 (-83763994227592) false).map Grid.toRows)
private def box28249_7_gram0_left : Option (Grid 12) := box28249_7_gram0_leftRows.map Grid.ofRows
private theorem box28249_7_gram0_left_eq : splitChild? row28249Orientation.signs box28249_7_gram0_run0 0 0 0 10 (-83763994227592) false = box28249_7_gram0_left := by decide +kernel

private def box28249_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram0_run0 0 0 0 10 (-83763994227592) true).map Grid.toRows)
private def box28249_7_gram0_right : Option (Grid 12) := box28249_7_gram0_rightRows.map Grid.ofRows
private theorem box28249_7_gram0_right_eq : splitChild? row28249Orientation.signs box28249_7_gram0_run0 0 0 0 10 (-83763994227592) true = box28249_7_gram0_right := by decide +kernel

private def box28249_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a981a190))).map Grid.toRows)
private def box28249_7_gram1_run0 : Option (Grid 12) := box28249_7_gram1_run0Rows.map Grid.ofRows
private theorem box28249_7_gram1_run0_eq : (box28249_7_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a981a190)) = box28249_7_gram1_run0 := by decide +kernel

private theorem box28249_7_gram1_run : box28249_7_gram0_left.bind (run row28249Orientation.signs 5 0xa091a981a190a981a190) = box28249_7_gram1_run0 :=
  box28249_7_gram1_run0_eq

private def box28249_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram1_run0 0 0 0 7 (79629503082678) false).map Grid.toRows)
private def box28249_7_gram1_left : Option (Grid 12) := box28249_7_gram1_leftRows.map Grid.ofRows
private theorem box28249_7_gram1_left_eq : splitChild? row28249Orientation.signs box28249_7_gram1_run0 0 0 0 7 (79629503082678) false = box28249_7_gram1_left := by decide +kernel

private def box28249_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram1_run0 0 0 0 7 (79629503082678) true).map Grid.toRows)
private def box28249_7_gram1_right : Option (Grid 12) := box28249_7_gram1_rightRows.map Grid.ofRows
private theorem box28249_7_gram1_right_eq : splitChild? row28249Orientation.signs box28249_7_gram1_run0 0 0 0 7 (79629503082678) true = box28249_7_gram1_right := by decide +kernel

private def box28249_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram1_left.bind (run row28249Orientation.signs 26 0x30a880a7a0978793a983a091a971a341a190a970a3709740714073a870a88793a091a3709740734070a88793a953957171909740))).map Grid.toRows)
private def box28249_7_gram2_run0 : Option (Grid 12) := box28249_7_gram2_run0Rows.map Grid.ofRows
private theorem box28249_7_gram2_run0_eq : (box28249_7_gram1_left.bind (run row28249Orientation.signs 26 0x30a880a7a0978793a983a091a971a341a190a970a3709740714073a870a88793a091a3709740734070a88793a953957171909740)) = box28249_7_gram2_run0 := by decide +kernel

private theorem box28249_7_gram2_run : box28249_7_gram1_left.bind (run row28249Orientation.signs 26 0x30a880a7a0978793a983a091a971a341a190a970a3709740714073a870a88793a091a3709740734070a88793a953957171909740) = box28249_7_gram2_run0 :=
  box28249_7_gram2_run0_eq

def box28249_7_gram2 : Tree 12 := .close 26 0x30a880a7a0978793a983a091a971a341a190a970a3709740714073a870a88793a091a3709740734070a88793a953957171909740
private theorem box28249_7_gram2_checked : box28249_7_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram2_run (by decide +kernel)

private def box28249_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_7_gram3_run0 : Option (Grid 12) := box28249_7_gram3_run0Rows.map Grid.ofRows
private theorem box28249_7_gram3_run0_eq : (box28249_7_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_7_gram3_run0 := by decide +kernel

private theorem box28249_7_gram3_run : box28249_7_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_7_gram3_run0 :=
  box28249_7_gram3_run0_eq

private def box28249_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram3_run0 0 0 0 10 (-134587714286287) false).map Grid.toRows)
private def box28249_7_gram3_left : Option (Grid 12) := box28249_7_gram3_leftRows.map Grid.ofRows
private theorem box28249_7_gram3_left_eq : splitChild? row28249Orientation.signs box28249_7_gram3_run0 0 0 0 10 (-134587714286287) false = box28249_7_gram3_left := by decide +kernel

private def box28249_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram3_run0 0 0 0 10 (-134587714286287) true).map Grid.toRows)
private def box28249_7_gram3_right : Option (Grid 12) := box28249_7_gram3_rightRows.map Grid.ofRows
private theorem box28249_7_gram3_right_eq : splitChild? row28249Orientation.signs box28249_7_gram3_run0 0 0 0 10 (-134587714286287) true = box28249_7_gram3_right := by decide +kernel

private def box28249_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram3_left.bind (run row28249Orientation.signs 1 0xa190))).map Grid.toRows)
private def box28249_7_gram4_run0 : Option (Grid 12) := box28249_7_gram4_run0Rows.map Grid.ofRows
private theorem box28249_7_gram4_run0_eq : (box28249_7_gram3_left.bind (run row28249Orientation.signs 1 0xa190)) = box28249_7_gram4_run0 := by decide +kernel

private theorem box28249_7_gram4_run : box28249_7_gram3_left.bind (run row28249Orientation.signs 1 0xa190) = box28249_7_gram4_run0 :=
  box28249_7_gram4_run0_eq

private def box28249_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram4_run0 0 0 0 7 (107962201798293) false).map Grid.toRows)
private def box28249_7_gram4_left : Option (Grid 12) := box28249_7_gram4_leftRows.map Grid.ofRows
private theorem box28249_7_gram4_left_eq : splitChild? row28249Orientation.signs box28249_7_gram4_run0 0 0 0 7 (107962201798293) false = box28249_7_gram4_left := by decide +kernel

private def box28249_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram4_run0 0 0 0 7 (107962201798293) true).map Grid.toRows)
private def box28249_7_gram4_right : Option (Grid 12) := box28249_7_gram4_rightRows.map Grid.ofRows
private theorem box28249_7_gram4_right_eq : splitChild? row28249Orientation.signs box28249_7_gram4_run0 0 0 0 7 (107962201798293) true = box28249_7_gram4_right := by decide +kernel

private def box28249_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram4_left.bind (run row28249Orientation.signs 8 0x987387a187a0a1907190a97097407340))).map Grid.toRows)
private def box28249_7_gram5_run0 : Option (Grid 12) := box28249_7_gram5_run0Rows.map Grid.ofRows
private theorem box28249_7_gram5_run0_eq : (box28249_7_gram4_left.bind (run row28249Orientation.signs 8 0x987387a187a0a1907190a97097407340)) = box28249_7_gram5_run0 := by decide +kernel

private theorem box28249_7_gram5_run : box28249_7_gram4_left.bind (run row28249Orientation.signs 8 0x987387a187a0a1907190a97097407340) = box28249_7_gram5_run0 :=
  box28249_7_gram5_run0_eq

def box28249_7_gram5 : Tree 12 := .close 8 0x987387a187a0a1907190a97097407340
private theorem box28249_7_gram5_checked : box28249_7_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram5_run (by decide +kernel)

private def box28249_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram4_right.bind (run row28249Orientation.signs 32 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a1984073402140213032104287718482738173217380737132703287a1a190734021304210321071842173703287a1a091a971a190a970327021307184703287a1a190a970a270327097437032a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_7_gram6_run0 : Option (Grid 12) := box28249_7_gram6_run0Rows.map Grid.ofRows
private theorem box28249_7_gram6_run0_eq : (box28249_7_gram4_right.bind (run row28249Orientation.signs 32 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a1984073402140213032104287718482738173217380737132703287a1a190734021304210321071842173703287a1a091a971a190a970327021307184703287a1a190a970a270327097437032a091a97187a03270974071407320)) = box28249_7_gram6_run0 := by decide +kernel

private def box28249_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram6_run0.bind (run row28249Orientation.signs 32 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a19840734021402130321042877184827381732173807371327032))).map Grid.toRows)
private def box28249_7_gram6_run32 : Option (Grid 12) := box28249_7_gram6_run32Rows.map Grid.ofRows
private theorem box28249_7_gram6_run32_eq : (box28249_7_gram6_run0.bind (run row28249Orientation.signs 32 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a19840734021402130321042877184827381732173807371327032)) = box28249_7_gram6_run32 := by decide +kernel

private def box28249_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram6_run32.bind (run row28249Orientation.signs 10 0xa043a482a382a47282a1a391a091a281a971a271))).map Grid.toRows)
private def box28249_7_gram6_run64 : Option (Grid 12) := box28249_7_gram6_run64Rows.map Grid.ofRows
private theorem box28249_7_gram6_run64_eq : (box28249_7_gram6_run32.bind (run row28249Orientation.signs 10 0xa043a482a382a47282a1a391a091a281a971a271)) = box28249_7_gram6_run64 := by decide +kernel

private theorem box28249_7_gram6_run : box28249_7_gram4_right.bind (run row28249Orientation.signs 74 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a1984073402140213032104287718482738173217380737132703287a1a190734021304210321071842173703287a1a091a971a190a970327021307184703287a1a190a970a270327097437032a091a97187a03270974071407320) = box28249_7_gram6_run64 :=
  run_from_eq row28249Orientation.signs 32 42 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a1984073402140213032104287718482738173217380737132703287a1a190734021304210321071842173703287a1a091a971a190a970327021307184703287a1a190a970a270327097437032a091a97187a03270974071407320 box28249_7_gram6_run0_eq (run_from_eq row28249Orientation.signs 32 10 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a19840734021402130321042877184827381732173807371327032 box28249_7_gram6_run32_eq (box28249_7_gram6_run64_eq))

def box28249_7_gram6 : Tree 12 := .close 74 0xa043a482a382a47282a1a391a091a281a971a27182714231a1907190a970974021402130321042877184849397838173974387327132703287a1984073402140213032104287718482738173217380737132703287a1a190734021304210321071842173703287a1a091a971a190a970327021307184703287a1a190a970a270327097437032a091a97187a03270974071407320
private theorem box28249_7_gram6_checked : box28249_7_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_7_gram6_run (by decide +kernel)

def box28249_7_gram4 : Tree 12 := .split 1 0xa190 0 7 (107962201798293) box28249_7_gram5 box28249_7_gram6
private theorem box28249_7_gram4_checked : box28249_7_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_7_gram4_run box28249_7_gram4_left_eq box28249_7_gram4_right_eq box28249_7_gram5_checked box28249_7_gram6_checked

private theorem box28249_7_gram7_run : box28249_7_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_7_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_7_gram3_right

private def box28249_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram3_right 0 0 0 7 (107962201798293) false).map Grid.toRows)
private def box28249_7_gram7_left : Option (Grid 12) := box28249_7_gram7_leftRows.map Grid.ofRows
private theorem box28249_7_gram7_left_eq : splitChild? row28249Orientation.signs box28249_7_gram3_right 0 0 0 7 (107962201798293) false = box28249_7_gram7_left := by decide +kernel

private def box28249_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram3_right 0 0 0 7 (107962201798293) true).map Grid.toRows)
private def box28249_7_gram7_right : Option (Grid 12) := box28249_7_gram7_rightRows.map Grid.ofRows
private theorem box28249_7_gram7_right_eq : splitChild? row28249Orientation.signs box28249_7_gram3_right 0 0 0 7 (107962201798293) true = box28249_7_gram7_right := by decide +kernel

private def box28249_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram7_left.bind (run row28249Orientation.signs 9 0x40a880a78793a083a490a390a97097407340))).map Grid.toRows)
private def box28249_7_gram8_run0 : Option (Grid 12) := box28249_7_gram8_run0Rows.map Grid.ofRows
private theorem box28249_7_gram8_run0_eq : (box28249_7_gram7_left.bind (run row28249Orientation.signs 9 0x40a880a78793a083a490a390a97097407340)) = box28249_7_gram8_run0 := by decide +kernel

private theorem box28249_7_gram8_run : box28249_7_gram7_left.bind (run row28249Orientation.signs 9 0x40a880a78793a083a490a390a97097407340) = box28249_7_gram8_run0 :=
  box28249_7_gram8_run0_eq

def box28249_7_gram8 : Tree 12 := .close 9 0x40a880a78793a083a490a390a97097407340
private theorem box28249_7_gram8_checked : box28249_7_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram8_run (by decide +kernel)

private def box28249_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram7_right.bind (run row28249Orientation.signs 3 0x703232707320))).map Grid.toRows)
private def box28249_7_gram9_run0 : Option (Grid 12) := box28249_7_gram9_run0Rows.map Grid.ofRows
private theorem box28249_7_gram9_run0_eq : (box28249_7_gram7_right.bind (run row28249Orientation.signs 3 0x703232707320)) = box28249_7_gram9_run0 := by decide +kernel

private theorem box28249_7_gram9_run : box28249_7_gram7_right.bind (run row28249Orientation.signs 3 0x703232707320) = box28249_7_gram9_run0 :=
  box28249_7_gram9_run0_eq

private def box28249_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram9_run0 0 0 0 10 (-109175854256940) false).map Grid.toRows)
private def box28249_7_gram9_left : Option (Grid 12) := box28249_7_gram9_leftRows.map Grid.ofRows
private theorem box28249_7_gram9_left_eq : splitChild? row28249Orientation.signs box28249_7_gram9_run0 0 0 0 10 (-109175854256940) false = box28249_7_gram9_left := by decide +kernel

private def box28249_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram9_run0 0 0 0 10 (-109175854256940) true).map Grid.toRows)
private def box28249_7_gram9_right : Option (Grid 12) := box28249_7_gram9_rightRows.map Grid.ofRows
private theorem box28249_7_gram9_right_eq : splitChild? row28249Orientation.signs box28249_7_gram9_run0 0 0 0 10 (-109175854256940) true = box28249_7_gram9_right := by decide +kernel

private def box28249_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram9_left.bind (run row28249Orientation.signs 24 0xa38282a132a0a190a970a270974073402130a3209743703232a0a2707340a382703232a0a320a38282a032a0a370a270))).map Grid.toRows)
private def box28249_7_gram10_run0 : Option (Grid 12) := box28249_7_gram10_run0Rows.map Grid.ofRows
private theorem box28249_7_gram10_run0_eq : (box28249_7_gram9_left.bind (run row28249Orientation.signs 24 0xa38282a132a0a190a970a270974073402130a3209743703232a0a2707340a382703232a0a320a38282a032a0a370a270)) = box28249_7_gram10_run0 := by decide +kernel

private theorem box28249_7_gram10_run : box28249_7_gram9_left.bind (run row28249Orientation.signs 24 0xa38282a132a0a190a970a270974073402130a3209743703232a0a2707340a382703232a0a320a38282a032a0a370a270) = box28249_7_gram10_run0 :=
  box28249_7_gram10_run0_eq

private def box28249_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram10_run0 0 0 0 10 (-121881784271614) false).map Grid.toRows)
private def box28249_7_gram10_left : Option (Grid 12) := box28249_7_gram10_leftRows.map Grid.ofRows
private theorem box28249_7_gram10_left_eq : splitChild? row28249Orientation.signs box28249_7_gram10_run0 0 0 0 10 (-121881784271614) false = box28249_7_gram10_left := by decide +kernel

private def box28249_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram10_run0 0 0 0 10 (-121881784271614) true).map Grid.toRows)
private def box28249_7_gram10_right : Option (Grid 12) := box28249_7_gram10_rightRows.map Grid.ofRows
private theorem box28249_7_gram10_right_eq : splitChild? row28249Orientation.signs box28249_7_gram10_run0 0 0 0 10 (-121881784271614) true = box28249_7_gram10_right := by decide +kernel

private def box28249_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram10_left.bind (run row28249Orientation.signs 16 0x312032a882a721a7718487a3a283a273a382873282a132a0a270a230a130a320))).map Grid.toRows)
private def box28249_7_gram11_run0 : Option (Grid 12) := box28249_7_gram11_run0Rows.map Grid.ofRows
private theorem box28249_7_gram11_run0_eq : (box28249_7_gram10_left.bind (run row28249Orientation.signs 16 0x312032a882a721a7718487a3a283a273a382873282a132a0a270a230a130a320)) = box28249_7_gram11_run0 := by decide +kernel

private theorem box28249_7_gram11_run : box28249_7_gram10_left.bind (run row28249Orientation.signs 16 0x312032a882a721a7718487a3a283a273a382873282a132a0a270a230a130a320) = box28249_7_gram11_run0 :=
  box28249_7_gram11_run0_eq

def box28249_7_gram11 : Tree 12 := .close 16 0x312032a882a721a7718487a3a283a273a382873282a132a0a270a230a130a320
private theorem box28249_7_gram11_checked : box28249_7_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram11_run (by decide +kernel)

private def box28249_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram10_right.bind (run row28249Orientation.signs 18 0xa074a493a983a38282a132a0a190a970a2709740a2302130a320a382703282a032a0a270))).map Grid.toRows)
private def box28249_7_gram12_run0 : Option (Grid 12) := box28249_7_gram12_run0Rows.map Grid.ofRows
private theorem box28249_7_gram12_run0_eq : (box28249_7_gram10_right.bind (run row28249Orientation.signs 18 0xa074a493a983a38282a132a0a190a970a2709740a2302130a320a382703282a032a0a270)) = box28249_7_gram12_run0 := by decide +kernel

private theorem box28249_7_gram12_run : box28249_7_gram10_right.bind (run row28249Orientation.signs 18 0xa074a493a983a38282a132a0a190a970a2709740a2302130a320a382703282a032a0a270) = box28249_7_gram12_run0 :=
  box28249_7_gram12_run0_eq

def box28249_7_gram12 : Tree 12 := .close 18 0xa074a493a983a38282a132a0a190a970a2709740a2302130a320a382703282a032a0a270
private theorem box28249_7_gram12_checked : box28249_7_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box28249_7_gram12_run (by decide +kernel)

def box28249_7_gram10 : Tree 12 := .split 24 0xa38282a132a0a190a970a270974073402130a3209743703232a0a2707340a382703232a0a320a38282a032a0a370a270 0 10 (-121881784271614) box28249_7_gram11 box28249_7_gram12
private theorem box28249_7_gram10_checked : box28249_7_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box28249_7_gram10_run box28249_7_gram10_left_eq box28249_7_gram10_right_eq box28249_7_gram11_checked box28249_7_gram12_checked

private def box28249_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram9_right.bind (run row28249Orientation.signs 32 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983a2737692a3827632703232a0a490a3907190a970a2709270974073409743a3827032ba8187a082a032a0a190a970a27097407340a382703282a032a0a370a270))).map Grid.toRows)
private def box28249_7_gram13_run0 : Option (Grid 12) := box28249_7_gram13_run0Rows.map Grid.ofRows
private theorem box28249_7_gram13_run0_eq : (box28249_7_gram9_right.bind (run row28249Orientation.signs 32 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983a2737692a3827632703232a0a490a3907190a970a2709270974073409743a3827032ba8187a082a032a0a190a970a27097407340a382703282a032a0a370a270)) = box28249_7_gram13_run0 := by decide +kernel

private def box28249_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram13_run0.bind (run row28249Orientation.signs 32 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983))).map Grid.toRows)
private def box28249_7_gram13_run32 : Option (Grid 12) := box28249_7_gram13_run32Rows.map Grid.ofRows
private theorem box28249_7_gram13_run32_eq : (box28249_7_gram13_run0.bind (run row28249Orientation.signs 32 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983)) = box28249_7_gram13_run32 := by decide +kernel

private def box28249_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram13_run32.bind (run row28249Orientation.signs 32 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0))).map Grid.toRows)
private def box28249_7_gram13_run64 : Option (Grid 12) := box28249_7_gram13_run64Rows.map Grid.ofRows
private theorem box28249_7_gram13_run64_eq : (box28249_7_gram13_run32.bind (run row28249Orientation.signs 32 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0)) = box28249_7_gram13_run64 := by decide +kernel

private def box28249_7_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram13_run64.bind (run row28249Orientation.signs 7 0x32bab3a8ba96b296a296a6b5b9a5))).map Grid.toRows)
private def box28249_7_gram13_run96 : Option (Grid 12) := box28249_7_gram13_run96Rows.map Grid.ofRows
private theorem box28249_7_gram13_run96_eq : (box28249_7_gram13_run64.bind (run row28249Orientation.signs 7 0x32bab3a8ba96b296a296a6b5b9a5)) = box28249_7_gram13_run96 := by decide +kernel

private theorem box28249_7_gram13_run : box28249_7_gram9_right.bind (run row28249Orientation.signs 103 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983a2737692a3827632703232a0a490a3907190a970a2709270974073409743a3827032ba8187a082a032a0a190a970a27097407340a382703282a032a0a370a270) = box28249_7_gram13_run96 :=
  run_from_eq row28249Orientation.signs 32 71 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983a2737692a3827632703232a0a490a3907190a970a2709270974073409743a3827032ba8187a082a032a0a190a970a27097407340a382703282a032a0a370a270 box28249_7_gram13_run0_eq (run_from_eq row28249Orientation.signs 32 39 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983 box28249_7_gram13_run32_eq (run_from_eq row28249Orientation.signs 32 7 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0 box28249_7_gram13_run64_eq (box28249_7_gram13_run96_eq)))

def box28249_7_gram13 : Tree 12 := .close 103 0x32bab3a8ba96b296a296a6b5b9a5a9836573a382a6327632b9a195a175a182a1957132a0ba90a190a970a2709740a34021309510921050a9b0a86397b1a5a983a2732173a3827632703275a132a0ba90a470a2709740a34063977394a983a2738273a382b0627632703287a182a032a0a390a190a970a470a270974071402130a620951050a9b0a863976097a983a2737692a3827632703232a0a490a3907190a970a2709270974073409743a3827032ba8187a082a032a0a190a970a27097407340a382703282a032a0a370a270
private theorem box28249_7_gram13_checked : box28249_7_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_7_gram13_run (by decide +kernel)

def box28249_7_gram9 : Tree 12 := .split 3 0x703232707320 0 10 (-109175854256940) box28249_7_gram10 box28249_7_gram13
private theorem box28249_7_gram9_checked : box28249_7_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_7_gram9_run box28249_7_gram9_left_eq box28249_7_gram9_right_eq box28249_7_gram10_checked box28249_7_gram13_checked

def box28249_7_gram7 : Tree 12 := .split 0 0x0 0 7 (107962201798293) box28249_7_gram8 box28249_7_gram9
private theorem box28249_7_gram7_checked : box28249_7_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_7_gram7_run box28249_7_gram7_left_eq box28249_7_gram7_right_eq box28249_7_gram8_checked box28249_7_gram9_checked

def box28249_7_gram3 : Tree 12 := .split 1 0x7032 0 10 (-134587714286287) box28249_7_gram4 box28249_7_gram7
private theorem box28249_7_gram3_checked : box28249_7_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_7_gram3_run box28249_7_gram3_left_eq box28249_7_gram3_right_eq box28249_7_gram4_checked box28249_7_gram7_checked

def box28249_7_gram1 : Tree 12 := .split 5 0xa091a981a190a981a190 0 7 (79629503082678) box28249_7_gram2 box28249_7_gram3
private theorem box28249_7_gram1_checked : box28249_7_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_7_gram1_run box28249_7_gram1_left_eq box28249_7_gram1_right_eq box28249_7_gram2_checked box28249_7_gram3_checked

private def box28249_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_7_gram14_run0 : Option (Grid 12) := box28249_7_gram14_run0Rows.map Grid.ofRows
private theorem box28249_7_gram14_run0_eq : (box28249_7_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_7_gram14_run0 := by decide +kernel

private theorem box28249_7_gram14_run : box28249_7_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_7_gram14_run0 :=
  box28249_7_gram14_run0_eq

private def box28249_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram14_run0 0 0 0 7 (79629503082678) false).map Grid.toRows)
private def box28249_7_gram14_left : Option (Grid 12) := box28249_7_gram14_leftRows.map Grid.ofRows
private theorem box28249_7_gram14_left_eq : splitChild? row28249Orientation.signs box28249_7_gram14_run0 0 0 0 7 (79629503082678) false = box28249_7_gram14_left := by decide +kernel

private def box28249_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram14_run0 0 0 0 7 (79629503082678) true).map Grid.toRows)
private def box28249_7_gram14_right : Option (Grid 12) := box28249_7_gram14_rightRows.map Grid.ofRows
private theorem box28249_7_gram14_right_eq : splitChild? row28249Orientation.signs box28249_7_gram14_run0 0 0 0 7 (79629503082678) true = box28249_7_gram14_right := by decide +kernel

private def box28249_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram14_left.bind (run row28249Orientation.signs 10 0xb05195105091b78195738741a4907190a9709740))).map Grid.toRows)
private def box28249_7_gram15_run0 : Option (Grid 12) := box28249_7_gram15_run0Rows.map Grid.ofRows
private theorem box28249_7_gram15_run0_eq : (box28249_7_gram14_left.bind (run row28249Orientation.signs 10 0xb05195105091b78195738741a4907190a9709740)) = box28249_7_gram15_run0 := by decide +kernel

private theorem box28249_7_gram15_run : box28249_7_gram14_left.bind (run row28249Orientation.signs 10 0xb05195105091b78195738741a4907190a9709740) = box28249_7_gram15_run0 :=
  box28249_7_gram15_run0_eq

private def box28249_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram15_run0 0 0 0 10 (-32389472366159) false).map Grid.toRows)
private def box28249_7_gram15_left : Option (Grid 12) := box28249_7_gram15_leftRows.map Grid.ofRows
private theorem box28249_7_gram15_left_eq : splitChild? row28249Orientation.signs box28249_7_gram15_run0 0 0 0 10 (-32389472366159) false = box28249_7_gram15_left := by decide +kernel

private def box28249_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram15_run0 0 0 0 10 (-32389472366159) true).map Grid.toRows)
private def box28249_7_gram15_right : Option (Grid 12) := box28249_7_gram15_rightRows.map Grid.ofRows
private theorem box28249_7_gram15_right_eq : splitChild? row28249Orientation.signs box28249_7_gram15_run0 0 0 0 10 (-32389472366159) true = box28249_7_gram15_right := by decide +kernel

private def box28249_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram15_left.bind (run row28249Orientation.signs 5 0x40a8a083a390a970a470))).map Grid.toRows)
private def box28249_7_gram16_run0 : Option (Grid 12) := box28249_7_gram16_run0Rows.map Grid.ofRows
private theorem box28249_7_gram16_run0_eq : (box28249_7_gram15_left.bind (run row28249Orientation.signs 5 0x40a8a083a390a970a470)) = box28249_7_gram16_run0 := by decide +kernel

private theorem box28249_7_gram16_run : box28249_7_gram15_left.bind (run row28249Orientation.signs 5 0x40a8a083a390a970a470) = box28249_7_gram16_run0 :=
  box28249_7_gram16_run0_eq

def box28249_7_gram16 : Tree 12 := .close 5 0x40a8a083a390a970a470
private theorem box28249_7_gram16_checked : box28249_7_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram16_run (by decide +kernel)

private def box28249_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram15_right.bind (run row28249Orientation.signs 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051874187a0a190b97098408430813050a9b7a8b0a887a380a3a983ba81a190a940a340))).map Grid.toRows)
private def box28249_7_gram17_run0 : Option (Grid 12) := box28249_7_gram17_run0Rows.map Grid.ofRows
private theorem box28249_7_gram17_run0_eq : (box28249_7_gram15_right.bind (run row28249Orientation.signs 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051874187a0a190b97098408430813050a9b7a8b0a887a380a3a983ba81a190a940a340)) = box28249_7_gram17_run0 := by decide +kernel

private theorem box28249_7_gram17_run : box28249_7_gram15_right.bind (run row28249Orientation.signs 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051874187a0a190b97098408430813050a9b7a8b0a887a380a3a983ba81a190a940a340) = box28249_7_gram17_run0 :=
  box28249_7_gram17_run0_eq

def box28249_7_gram17 : Tree 12 := .close 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051874187a0a190b97098408430813050a9b7a8b0a887a380a3a983ba81a190a940a340
private theorem box28249_7_gram17_checked : box28249_7_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box28249_7_gram17_run (by decide +kernel)

def box28249_7_gram15 : Tree 12 := .split 10 0xb05195105091b78195738741a4907190a9709740 0 10 (-32389472366159) box28249_7_gram16 box28249_7_gram17
private theorem box28249_7_gram15_checked : box28249_7_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box28249_7_gram15_run box28249_7_gram15_left_eq box28249_7_gram15_right_eq box28249_7_gram16_checked box28249_7_gram17_checked

private def box28249_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram14_right.bind (run row28249Orientation.signs 4 0x7140703232709740))).map Grid.toRows)
private def box28249_7_gram18_run0 : Option (Grid 12) := box28249_7_gram18_run0Rows.map Grid.ofRows
private theorem box28249_7_gram18_run0_eq : (box28249_7_gram14_right.bind (run row28249Orientation.signs 4 0x7140703232709740)) = box28249_7_gram18_run0 := by decide +kernel

private theorem box28249_7_gram18_run : box28249_7_gram14_right.bind (run row28249Orientation.signs 4 0x7140703232709740) = box28249_7_gram18_run0 :=
  box28249_7_gram18_run0_eq

private def box28249_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram18_run0 0 0 0 10 (-32389472366159) false).map Grid.toRows)
private def box28249_7_gram18_left : Option (Grid 12) := box28249_7_gram18_leftRows.map Grid.ofRows
private theorem box28249_7_gram18_left_eq : splitChild? row28249Orientation.signs box28249_7_gram18_run0 0 0 0 10 (-32389472366159) false = box28249_7_gram18_left := by decide +kernel

private def box28249_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram18_run0 0 0 0 10 (-32389472366159) true).map Grid.toRows)
private def box28249_7_gram18_right : Option (Grid 12) := box28249_7_gram18_rightRows.map Grid.ofRows
private theorem box28249_7_gram18_right_eq : splitChild? row28249Orientation.signs box28249_7_gram18_run0 0 0 0 10 (-32389472366159) true = box28249_7_gram18_right := by decide +kernel

private def box28249_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram18_left.bind (run row28249Orientation.signs 2 0xb0a8a430))).map Grid.toRows)
private def box28249_7_gram19_run0 : Option (Grid 12) := box28249_7_gram19_run0Rows.map Grid.ofRows
private theorem box28249_7_gram19_run0_eq : (box28249_7_gram18_left.bind (run row28249Orientation.signs 2 0xb0a8a430)) = box28249_7_gram19_run0 := by decide +kernel

private theorem box28249_7_gram19_run : box28249_7_gram18_left.bind (run row28249Orientation.signs 2 0xb0a8a430) = box28249_7_gram19_run0 :=
  box28249_7_gram19_run0_eq

private def box28249_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram19_run0 0 0 0 7 (107962201798293) false).map Grid.toRows)
private def box28249_7_gram19_left : Option (Grid 12) := box28249_7_gram19_leftRows.map Grid.ofRows
private theorem box28249_7_gram19_left_eq : splitChild? row28249Orientation.signs box28249_7_gram19_run0 0 0 0 7 (107962201798293) false = box28249_7_gram19_left := by decide +kernel

private def box28249_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram19_run0 0 0 0 7 (107962201798293) true).map Grid.toRows)
private def box28249_7_gram19_right : Option (Grid 12) := box28249_7_gram19_rightRows.map Grid.ofRows
private theorem box28249_7_gram19_right_eq : splitChild? row28249Orientation.signs box28249_7_gram19_run0 0 0 0 7 (107962201798293) true = box28249_7_gram19_right := by decide +kernel

private def box28249_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram19_left.bind (run row28249Orientation.signs 32 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970b7a86397b796b1a5b062ba90b970b7a86097b0627632ba81b781a1906397609787a38793a9837632a3407140639776927190a970a470a3709270327097407340))).map Grid.toRows)
private def box28249_7_gram20_run0 : Option (Grid 12) := box28249_7_gram20_run0Rows.map Grid.ofRows
private theorem box28249_7_gram20_run0_eq : (box28249_7_gram19_left.bind (run row28249Orientation.signs 32 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970b7a86397b796b1a5b062ba90b970b7a86097b0627632ba81b781a1906397609787a38793a9837632a3407140639776927190a970a470a3709270327097407340)) = box28249_7_gram20_run0 := by decide +kernel

private def box28249_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram20_run0.bind (run row28249Orientation.signs 27 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970))).map Grid.toRows)
private def box28249_7_gram20_run32 : Option (Grid 12) := box28249_7_gram20_run32Rows.map Grid.ofRows
private theorem box28249_7_gram20_run32_eq : (box28249_7_gram20_run0.bind (run row28249Orientation.signs 27 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970)) = box28249_7_gram20_run32 := by decide +kernel

private theorem box28249_7_gram20_run : box28249_7_gram19_left.bind (run row28249Orientation.signs 59 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970b7a86397b796b1a5b062ba90b970b7a86097b0627632ba81b781a1906397609787a38793a9837632a3407140639776927190a970a470a3709270327097407340) = box28249_7_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 27 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970b7a86397b796b1a5b062ba90b970b7a86097b0627632ba81b781a1906397609787a38793a9837632a3407140639776927190a970a470a3709270327097407340 box28249_7_gram20_run0_eq (box28249_7_gram20_run32_eq)

def box28249_7_gram20 : Tree 12 := .close 59 0xa9b0a970a0b9a9b8b9a8b072b062ba71a190a9b8b7a86097b796b2967632ba71b971a190a9b8b7a86397b796b1a57632b971ba90b970b7a86397b796b1a5b062ba90b970b7a86097b0627632ba81b781a1906397609787a38793a9837632a3407140639776927190a970a470a3709270327097407340
private theorem box28249_7_gram20_checked : box28249_7_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram20_run (by decide +kernel)

private def box28249_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram19_right.bind (run row28249Orientation.signs 10 0x80a39743a970a370703232709740703232707320))).map Grid.toRows)
private def box28249_7_gram21_run0 : Option (Grid 12) := box28249_7_gram21_run0Rows.map Grid.ofRows
private theorem box28249_7_gram21_run0_eq : (box28249_7_gram19_right.bind (run row28249Orientation.signs 10 0x80a39743a970a370703232709740703232707320)) = box28249_7_gram21_run0 := by decide +kernel

private theorem box28249_7_gram21_run : box28249_7_gram19_right.bind (run row28249Orientation.signs 10 0x80a39743a970a370703232709740703232707320) = box28249_7_gram21_run0 :=
  box28249_7_gram21_run0_eq

private def box28249_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram21_run0 0 0 0 10 (-58076733296876) false).map Grid.toRows)
private def box28249_7_gram21_left : Option (Grid 12) := box28249_7_gram21_leftRows.map Grid.ofRows
private theorem box28249_7_gram21_left_eq : splitChild? row28249Orientation.signs box28249_7_gram21_run0 0 0 0 10 (-58076733296876) false = box28249_7_gram21_left := by decide +kernel

private def box28249_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_7_gram21_run0 0 0 0 10 (-58076733296876) true).map Grid.toRows)
private def box28249_7_gram21_right : Option (Grid 12) := box28249_7_gram21_rightRows.map Grid.ofRows
private theorem box28249_7_gram21_right_eq : splitChild? row28249Orientation.signs box28249_7_gram21_run0 0 0 0 10 (-58076733296876) true = box28249_7_gram21_right := by decide +kernel

private def box28249_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram21_left.bind (run row28249Orientation.signs 32 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b0627632ba90a190a970a270974071402130a620b0a8639760977394719480a376927632703292a032a0ba90a970a370a2709740b0a87032ba8132a0a190a270a940))).map Grid.toRows)
private def box28249_7_gram22_run0 : Option (Grid 12) := box28249_7_gram22_run0Rows.map Grid.ofRows
private theorem box28249_7_gram22_run0_eq : (box28249_7_gram21_left.bind (run row28249Orientation.signs 32 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b0627632ba90a190a970a270974071402130a620b0a8639760977394719480a376927632703292a032a0ba90a970a370a2709740b0a87032ba8132a0a190a270a940)) = box28249_7_gram22_run0 := by decide +kernel

private def box28249_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram22_run0.bind (run row28249Orientation.signs 32 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b062))).map Grid.toRows)
private def box28249_7_gram22_run32 : Option (Grid 12) := box28249_7_gram22_run32Rows.map Grid.ofRows
private theorem box28249_7_gram22_run32_eq : (box28249_7_gram22_run0.bind (run row28249Orientation.signs 32 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b062)) = box28249_7_gram22_run32 := by decide +kernel

private def box28249_7_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram22_run32.bind (run row28249Orientation.signs 7 0xa96292a0a970a9309720a3b8b3a8))).map Grid.toRows)
private def box28249_7_gram22_run64 : Option (Grid 12) := box28249_7_gram22_run64Rows.map Grid.ofRows
private theorem box28249_7_gram22_run64_eq : (box28249_7_gram22_run32.bind (run row28249Orientation.signs 7 0xa96292a0a970a9309720a3b8b3a8)) = box28249_7_gram22_run64 := by decide +kernel

private theorem box28249_7_gram22_run : box28249_7_gram21_left.bind (run row28249Orientation.signs 71 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b0627632ba90a190a970a270974071402130a620b0a8639760977394719480a376927632703292a032a0ba90a970a370a2709740b0a87032ba8132a0a190a270a940) = box28249_7_gram22_run64 :=
  run_from_eq row28249Orientation.signs 32 39 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b0627632ba90a190a970a270974071402130a620b0a8639760977394719480a376927632703292a032a0ba90a970a370a2709740b0a87032ba8132a0a190a270a940 box28249_7_gram22_run0_eq (run_from_eq row28249Orientation.signs 32 7 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b062 box28249_7_gram22_run32_eq (box28249_7_gram22_run64_eq))

def box28249_7_gram22 : Tree 12 := .close 71 0xa96292a0a970a9309720a3b8b3a892b6ba96a296a6b5b983b3a2a38282b1ba21b296a296a6b5b1a56573a6327632b9a175a1b97192a082a032a0ba909210b7a86397b1a587a387932173b762b0627632ba90a190a970a270974071402130a620b0a8639760977394719480a376927632703292a032a0ba90a970a370a2709740b0a87032ba8132a0a190a270a940
private theorem box28249_7_gram22_checked : box28249_7_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box28249_7_gram22_run (by decide +kernel)

private def box28249_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram21_right.bind (run row28249Orientation.signs 22 0x21b8b296b1a52173b9a092a082a0ba90a1907190a970a27097402130b0a880a37032ba8132a0a190a370a270))).map Grid.toRows)
private def box28249_7_gram23_run0 : Option (Grid 12) := box28249_7_gram23_run0Rows.map Grid.ofRows
private theorem box28249_7_gram23_run0_eq : (box28249_7_gram21_right.bind (run row28249Orientation.signs 22 0x21b8b296b1a52173b9a092a082a0ba90a1907190a970a27097402130b0a880a37032ba8132a0a190a370a270)) = box28249_7_gram23_run0 := by decide +kernel

private theorem box28249_7_gram23_run : box28249_7_gram21_right.bind (run row28249Orientation.signs 22 0x21b8b296b1a52173b9a092a082a0ba90a1907190a970a27097402130b0a880a37032ba8132a0a190a370a270) = box28249_7_gram23_run0 :=
  box28249_7_gram23_run0_eq

def box28249_7_gram23 : Tree 12 := .close 22 0x21b8b296b1a52173b9a092a082a0ba90a1907190a970a27097402130b0a880a37032ba8132a0a190a370a270
private theorem box28249_7_gram23_checked : box28249_7_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box28249_7_gram23_run (by decide +kernel)

def box28249_7_gram21 : Tree 12 := .split 10 0x80a39743a970a370703232709740703232707320 0 10 (-58076733296876) box28249_7_gram22 box28249_7_gram23
private theorem box28249_7_gram21_checked : box28249_7_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box28249_7_gram21_run box28249_7_gram21_left_eq box28249_7_gram21_right_eq box28249_7_gram22_checked box28249_7_gram23_checked

def box28249_7_gram19 : Tree 12 := .split 2 0xb0a8a430 0 7 (107962201798293) box28249_7_gram20 box28249_7_gram21
private theorem box28249_7_gram19_checked : box28249_7_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box28249_7_gram19_run box28249_7_gram19_left_eq box28249_7_gram19_right_eq box28249_7_gram20_checked box28249_7_gram21_checked

private def box28249_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_7_gram18_right.bind (run row28249Orientation.signs 27 0x98b1b981b9a0b0a8b1a5b081b971ba90b7a8b0a8b1a587a380a3ba81b78187a0a190a940a3408130719480a397a0a470a370a940a430))).map Grid.toRows)
private def box28249_7_gram24_run0 : Option (Grid 12) := box28249_7_gram24_run0Rows.map Grid.ofRows
private theorem box28249_7_gram24_run0_eq : (box28249_7_gram18_right.bind (run row28249Orientation.signs 27 0x98b1b981b9a0b0a8b1a5b081b971ba90b7a8b0a8b1a587a380a3ba81b78187a0a190a940a3408130719480a397a0a470a370a940a430)) = box28249_7_gram24_run0 := by decide +kernel

private theorem box28249_7_gram24_run : box28249_7_gram18_right.bind (run row28249Orientation.signs 27 0x98b1b981b9a0b0a8b1a5b081b971ba90b7a8b0a8b1a587a380a3ba81b78187a0a190a940a3408130719480a397a0a470a370a940a430) = box28249_7_gram24_run0 :=
  box28249_7_gram24_run0_eq

def box28249_7_gram24 : Tree 12 := .close 27 0x98b1b981b9a0b0a8b1a5b081b971ba90b7a8b0a8b1a587a380a3ba81b78187a0a190a940a3408130719480a397a0a470a370a940a430
private theorem box28249_7_gram24_checked : box28249_7_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box28249_7_gram24_run (by decide +kernel)

def box28249_7_gram18 : Tree 12 := .split 4 0x7140703232709740 0 10 (-32389472366159) box28249_7_gram19 box28249_7_gram24
private theorem box28249_7_gram18_checked : box28249_7_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box28249_7_gram18_run box28249_7_gram18_left_eq box28249_7_gram18_right_eq box28249_7_gram19_checked box28249_7_gram24_checked

def box28249_7_gram14 : Tree 12 := .split 1 0xa930 0 7 (79629503082678) box28249_7_gram15 box28249_7_gram18
private theorem box28249_7_gram14_checked : box28249_7_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_7_gram14_run box28249_7_gram14_left_eq box28249_7_gram14_right_eq box28249_7_gram15_checked box28249_7_gram18_checked

def box28249_7_gram0 : Tree 12 := .split 5 0x6390a083904395318230 0 10 (-83763994227592) box28249_7_gram1 box28249_7_gram14
private theorem box28249_7_gram0_checked : box28249_7_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_7_start = true :=
  Tree.checkToFrom_split_eq box28249_7_gram0_run box28249_7_gram0_left_eq box28249_7_gram0_right_eq box28249_7_gram1_checked box28249_7_gram14_checked

def box28249_7 : CoherenceTree 12 := .box box28249_7_gram0

theorem box28249_7_checked : box28249_7.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box28249_7_gram0)
    box28249_7_start_eq box28249_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
