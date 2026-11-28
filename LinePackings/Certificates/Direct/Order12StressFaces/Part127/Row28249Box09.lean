module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box28249_9_start : Option (Grid 12) := box28249_9_startRows.map Grid.ofRows
private theorem box28249_9_start_eq : (some (angleStart row28249Pattern row28249Cuts (207112806300908, 207482242207841))) = box28249_9_start := by decide +kernel

private def box28249_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230))).map Grid.toRows)
private def box28249_9_gram0_run0 : Option (Grid 12) := box28249_9_gram0_run0Rows.map Grid.ofRows
private theorem box28249_9_gram0_run0_eq : (box28249_9_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230)) = box28249_9_gram0_run0 := by decide +kernel

private theorem box28249_9_gram0_run : box28249_9_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230) = box28249_9_gram0_run0 :=
  box28249_9_gram0_run0_eq

private def box28249_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram0_run0 0 0 0 10 (-82824044112922) false).map Grid.toRows)
private def box28249_9_gram0_left : Option (Grid 12) := box28249_9_gram0_leftRows.map Grid.ofRows
private theorem box28249_9_gram0_left_eq : splitChild? row28249Orientation.signs box28249_9_gram0_run0 0 0 0 10 (-82824044112922) false = box28249_9_gram0_left := by decide +kernel

private def box28249_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram0_run0 0 0 0 10 (-82824044112922) true).map Grid.toRows)
private def box28249_9_gram0_right : Option (Grid 12) := box28249_9_gram0_rightRows.map Grid.ofRows
private theorem box28249_9_gram0_right_eq : splitChild? row28249Orientation.signs box28249_9_gram0_run0 0 0 0 10 (-82824044112922) true = box28249_9_gram0_right := by decide +kernel

private def box28249_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981))).map Grid.toRows)
private def box28249_9_gram1_run0 : Option (Grid 12) := box28249_9_gram1_run0Rows.map Grid.ofRows
private theorem box28249_9_gram1_run0_eq : (box28249_9_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981)) = box28249_9_gram1_run0 := by decide +kernel

private theorem box28249_9_gram1_run : box28249_9_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981) = box28249_9_gram1_run0 :=
  box28249_9_gram1_run0_eq

private def box28249_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram1_run0 0 0 0 7 (80480235959032) false).map Grid.toRows)
private def box28249_9_gram1_left : Option (Grid 12) := box28249_9_gram1_leftRows.map Grid.ofRows
private theorem box28249_9_gram1_left_eq : splitChild? row28249Orientation.signs box28249_9_gram1_run0 0 0 0 7 (80480235959032) false = box28249_9_gram1_left := by decide +kernel

private def box28249_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram1_run0 0 0 0 7 (80480235959032) true).map Grid.toRows)
private def box28249_9_gram1_right : Option (Grid 12) := box28249_9_gram1_rightRows.map Grid.ofRows
private theorem box28249_9_gram1_right_eq : splitChild? row28249Orientation.signs box28249_9_gram1_run0 0 0 0 7 (80480235959032) true = box28249_9_gram1_right := by decide +kernel

private def box28249_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram1_left.bind (run row28249Orientation.signs 26 0x80a4a084a47070a880a78793a091a490a9709740734070a88793a953a0919740734070a887939573a95395719740734071407130))).map Grid.toRows)
private def box28249_9_gram2_run0 : Option (Grid 12) := box28249_9_gram2_run0Rows.map Grid.ofRows
private theorem box28249_9_gram2_run0_eq : (box28249_9_gram1_left.bind (run row28249Orientation.signs 26 0x80a4a084a47070a880a78793a091a490a9709740734070a88793a953a0919740734070a887939573a95395719740734071407130)) = box28249_9_gram2_run0 := by decide +kernel

private theorem box28249_9_gram2_run : box28249_9_gram1_left.bind (run row28249Orientation.signs 26 0x80a4a084a47070a880a78793a091a490a9709740734070a88793a953a0919740734070a887939573a95395719740734071407130) = box28249_9_gram2_run0 :=
  box28249_9_gram2_run0_eq

def box28249_9_gram2 : Tree 12 := .close 26 0x80a4a084a47070a880a78793a091a490a9709740734070a88793a953a0919740734070a887939573a95395719740734071407130
private theorem box28249_9_gram2_checked : box28249_9_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram2_run (by decide +kernel)

private def box28249_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram1_right.bind (run row28249Orientation.signs 2 0x70323270))).map Grid.toRows)
private def box28249_9_gram3_run0 : Option (Grid 12) := box28249_9_gram3_run0Rows.map Grid.ofRows
private theorem box28249_9_gram3_run0_eq : (box28249_9_gram1_right.bind (run row28249Orientation.signs 2 0x70323270)) = box28249_9_gram3_run0 := by decide +kernel

private theorem box28249_9_gram3_run : box28249_9_gram1_right.bind (run row28249Orientation.signs 2 0x70323270) = box28249_9_gram3_run0 :=
  box28249_9_gram3_run0_eq

private def box28249_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram3_run0 0 0 0 10 (-132705745308620) false).map Grid.toRows)
private def box28249_9_gram3_left : Option (Grid 12) := box28249_9_gram3_leftRows.map Grid.ofRows
private theorem box28249_9_gram3_left_eq : splitChild? row28249Orientation.signs box28249_9_gram3_run0 0 0 0 10 (-132705745308620) false = box28249_9_gram3_left := by decide +kernel

private def box28249_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram3_run0 0 0 0 10 (-132705745308620) true).map Grid.toRows)
private def box28249_9_gram3_right : Option (Grid 12) := box28249_9_gram3_rightRows.map Grid.ofRows
private theorem box28249_9_gram3_right_eq : splitChild? row28249Orientation.signs box28249_9_gram3_run0 0 0 0 10 (-132705745308620) true = box28249_9_gram3_right := by decide +kernel

private def box28249_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram3_left.bind (run row28249Orientation.signs 1 0xa190))).map Grid.toRows)
private def box28249_9_gram4_run0 : Option (Grid 12) := box28249_9_gram4_run0Rows.map Grid.ofRows
private theorem box28249_9_gram4_run0_eq : (box28249_9_gram3_left.bind (run row28249Orientation.signs 1 0xa190)) = box28249_9_gram4_run0 := by decide +kernel

private theorem box28249_9_gram4_run : box28249_9_gram3_left.bind (run row28249Orientation.signs 1 0xa190) = box28249_9_gram4_run0 :=
  box28249_9_gram4_run0_eq

private def box28249_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram4_run0 0 0 0 7 (108052213341001) false).map Grid.toRows)
private def box28249_9_gram4_left : Option (Grid 12) := box28249_9_gram4_leftRows.map Grid.ofRows
private theorem box28249_9_gram4_left_eq : splitChild? row28249Orientation.signs box28249_9_gram4_run0 0 0 0 7 (108052213341001) false = box28249_9_gram4_left := by decide +kernel

private def box28249_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram4_run0 0 0 0 7 (108052213341001) true).map Grid.toRows)
private def box28249_9_gram4_right : Option (Grid 12) := box28249_9_gram4_rightRows.map Grid.ofRows
private theorem box28249_9_gram4_right_eq : splitChild? row28249Orientation.signs box28249_9_gram4_run0 0 0 0 7 (108052213341001) true = box28249_9_gram4_right := by decide +kernel

private def box28249_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram4_left.bind (run row28249Orientation.signs 10 0x807487938093987387a187a0a1907190a9709740))).map Grid.toRows)
private def box28249_9_gram5_run0 : Option (Grid 12) := box28249_9_gram5_run0Rows.map Grid.ofRows
private theorem box28249_9_gram5_run0_eq : (box28249_9_gram4_left.bind (run row28249Orientation.signs 10 0x807487938093987387a187a0a1907190a9709740)) = box28249_9_gram5_run0 := by decide +kernel

private theorem box28249_9_gram5_run : box28249_9_gram4_left.bind (run row28249Orientation.signs 10 0x807487938093987387a187a0a1907190a9709740) = box28249_9_gram5_run0 :=
  box28249_9_gram5_run0_eq

def box28249_9_gram5 : Tree 12 := .close 10 0x807487938093987387a187a0a1907190a9709740
private theorem box28249_9_gram5_checked : box28249_9_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram5_run (by decide +kernel)

private def box28249_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram4_right.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091a971a190213032107184217387a1a091a971a190a9703270974021307184703287a1a091a190a97032707140719497437032a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_9_gram6_run0 : Option (Grid 12) := box28249_9_gram6_run0Rows.map Grid.ofRows
private theorem box28249_9_gram6_run0_eq : (box28249_9_gram4_right.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091a971a190213032107184217387a1a091a971a190a9703270974021307184703287a1a091a190a97032707140719497437032a091a97187a03270974071407320)) = box28249_9_gram6_run0 := by decide +kernel

private def box28249_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram6_run0.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091))).map Grid.toRows)
private def box28249_9_gram6_run32 : Option (Grid 12) := box28249_9_gram6_run32Rows.map Grid.ofRows
private theorem box28249_9_gram6_run32_eq : (box28249_9_gram6_run0.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091)) = box28249_9_gram6_run32 := by decide +kernel

private def box28249_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram6_run32.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a190984021303210))).map Grid.toRows)
private def box28249_9_gram6_run64 : Option (Grid 12) := box28249_9_gram6_run64Rows.map Grid.ofRows
private theorem box28249_9_gram6_run64_eq : (box28249_9_gram6_run32.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a190984021303210)) = box28249_9_gram6_run64 := by decide +kernel

private def box28249_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram6_run64.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971))).map Grid.toRows)
private def box28249_9_gram6_run96 : Option (Grid 12) := box28249_9_gram6_run96Rows.map Grid.ofRows
private theorem box28249_9_gram6_run96_eq : (box28249_9_gram6_run64.bind (run row28249Orientation.signs 32 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971)) = box28249_9_gram6_run96 := by decide +kernel

private def box28249_9_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram6_run96.bind (run row28249Orientation.signs 10 0x4287718484938273817387327132703287a1a091))).map Grid.toRows)
private def box28249_9_gram6_run128 : Option (Grid 12) := box28249_9_gram6_run128Rows.map Grid.ofRows
private theorem box28249_9_gram6_run128_eq : (box28249_9_gram6_run96.bind (run row28249Orientation.signs 10 0x4287718484938273817387327132703287a1a091)) = box28249_9_gram6_run128 := by decide +kernel

private theorem box28249_9_gram6_run : box28249_9_gram4_right.bind (run row28249Orientation.signs 138 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091a971a190213032107184217387a1a091a971a190a9703270974021307184703287a1a091a190a97032707140719497437032a091a97187a03270974071407320) = box28249_9_gram6_run128 :=
  run_from_eq row28249Orientation.signs 32 106 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091a971a190213032107184217387a1a091a971a190a9703270974021307184703287a1a091a190a97032707140719497437032a091a97187a03270974071407320 box28249_9_gram6_run0_eq (run_from_eq row28249Orientation.signs 32 74 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091 box28249_9_gram6_run32_eq (run_from_eq row28249Orientation.signs 32 42 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a190984021303210 box28249_9_gram6_run64_eq (run_from_eq row28249Orientation.signs 32 10 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971 box28249_9_gram6_run96_eq (box28249_9_gram6_run128_eq))))

private def box28249_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram6_run128 0 0 0 10 (-153577480974731) false).map Grid.toRows)
private def box28249_9_gram6_left : Option (Grid 12) := box28249_9_gram6_leftRows.map Grid.ofRows
private theorem box28249_9_gram6_left_eq : splitChild? row28249Orientation.signs box28249_9_gram6_run128 0 0 0 10 (-153577480974731) false = box28249_9_gram6_left := by decide +kernel

private def box28249_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram6_run128 0 0 0 10 (-153577480974731) true).map Grid.toRows)
private def box28249_9_gram6_right : Option (Grid 12) := box28249_9_gram6_rightRows.map Grid.ofRows
private theorem box28249_9_gram6_right_eq : splitChild? row28249Orientation.signs box28249_9_gram6_run128 0 0 0 10 (-153577480974731) true = box28249_9_gram6_right := by decide +kernel

private def box28249_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram6_left.bind (run row28249Orientation.signs 12 0x81747182813287a182a1a271a190a970a270214021303210))).map Grid.toRows)
private def box28249_9_gram7_run0 : Option (Grid 12) := box28249_9_gram7_run0Rows.map Grid.ofRows
private theorem box28249_9_gram7_run0_eq : (box28249_9_gram6_left.bind (run row28249Orientation.signs 12 0x81747182813287a182a1a271a190a970a270214021303210)) = box28249_9_gram7_run0 := by decide +kernel

private theorem box28249_9_gram7_run : box28249_9_gram6_left.bind (run row28249Orientation.signs 12 0x81747182813287a182a1a271a190a970a270214021303210) = box28249_9_gram7_run0 :=
  box28249_9_gram7_run0_eq

def box28249_9_gram7 : Tree 12 := .close 12 0x81747182813287a182a1a271a190a970a270214021303210
private theorem box28249_9_gram7_checked : box28249_9_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram7_run (by decide +kernel)

private def box28249_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram6_right.bind (run row28249Orientation.signs 27 0xa043a482a382a47282a14231a190a97097402140a230213032104287a2738173a3828732703287a1a190a970a370a270214021303210))).map Grid.toRows)
private def box28249_9_gram8_run0 : Option (Grid 12) := box28249_9_gram8_run0Rows.map Grid.ofRows
private theorem box28249_9_gram8_run0_eq : (box28249_9_gram6_right.bind (run row28249Orientation.signs 27 0xa043a482a382a47282a14231a190a97097402140a230213032104287a2738173a3828732703287a1a190a970a370a270214021303210)) = box28249_9_gram8_run0 := by decide +kernel

private theorem box28249_9_gram8_run : box28249_9_gram6_right.bind (run row28249Orientation.signs 27 0xa043a482a382a47282a14231a190a97097402140a230213032104287a2738173a3828732703287a1a190a970a370a270214021303210) = box28249_9_gram8_run0 :=
  box28249_9_gram8_run0_eq

def box28249_9_gram8 : Tree 12 := .close 27 0xa043a482a382a47282a14231a190a97097402140a230213032104287a2738173a3828732703287a1a190a970a370a270214021303210
private theorem box28249_9_gram8_checked : box28249_9_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box28249_9_gram8_run (by decide +kernel)

def box28249_9_gram6 : Tree 12 := .split 138 0x4287718484938273817387327132703287a1a091a971a1909840214021304210321042877184849382738173217380737132703287a1a971a190984021303210718484938173217380737132703287a1a091a971a190984021303210718484938173217380737132703287a1a971a1909840974021303210718484938173217380737132703287a1a091a971a19098402130321071848173217380737132703287a1a091a971a1902130321071842173713287a1a971a1902130321071842173713287a1a971a190213032107184217387a1a091a971a190213032107184217387a1a091a971a190a9703270974021307184703287a1a091a190a97032707140719497437032a091a97187a03270974071407320 0 10 (-153577480974731) box28249_9_gram7 box28249_9_gram8
private theorem box28249_9_gram6_checked : box28249_9_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram6_run box28249_9_gram6_left_eq box28249_9_gram6_right_eq box28249_9_gram7_checked box28249_9_gram8_checked

def box28249_9_gram4 : Tree 12 := .split 1 0xa190 0 7 (108052213341001) box28249_9_gram5 box28249_9_gram6
private theorem box28249_9_gram4_checked : box28249_9_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_9_gram4_run box28249_9_gram4_left_eq box28249_9_gram4_right_eq box28249_9_gram5_checked box28249_9_gram6_checked

private theorem box28249_9_gram9_run : box28249_9_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_9_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_9_gram3_right

private def box28249_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram3_right 0 0 0 7 (108052213341001) false).map Grid.toRows)
private def box28249_9_gram9_left : Option (Grid 12) := box28249_9_gram9_leftRows.map Grid.ofRows
private theorem box28249_9_gram9_left_eq : splitChild? row28249Orientation.signs box28249_9_gram3_right 0 0 0 7 (108052213341001) false = box28249_9_gram9_left := by decide +kernel

private def box28249_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram3_right 0 0 0 7 (108052213341001) true).map Grid.toRows)
private def box28249_9_gram9_right : Option (Grid 12) := box28249_9_gram9_rightRows.map Grid.ofRows
private theorem box28249_9_gram9_right_eq : splitChild? row28249Orientation.signs box28249_9_gram3_right 0 0 0 7 (108052213341001) true = box28249_9_gram9_right := by decide +kernel

private def box28249_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram9_left.bind (run row28249Orientation.signs 5 0x73a88793a37097407340))).map Grid.toRows)
private def box28249_9_gram10_run0 : Option (Grid 12) := box28249_9_gram10_run0Rows.map Grid.ofRows
private theorem box28249_9_gram10_run0_eq : (box28249_9_gram9_left.bind (run row28249Orientation.signs 5 0x73a88793a37097407340)) = box28249_9_gram10_run0 := by decide +kernel

private theorem box28249_9_gram10_run : box28249_9_gram9_left.bind (run row28249Orientation.signs 5 0x73a88793a37097407340) = box28249_9_gram10_run0 :=
  box28249_9_gram10_run0_eq

def box28249_9_gram10 : Tree 12 := .close 5 0x73a88793a37097407340
private theorem box28249_9_gram10_checked : box28249_9_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram10_run (by decide +kernel)

private def box28249_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram9_right.bind (run row28249Orientation.signs 4 0x9743703232707320))).map Grid.toRows)
private def box28249_9_gram11_run0 : Option (Grid 12) := box28249_9_gram11_run0Rows.map Grid.ofRows
private theorem box28249_9_gram11_run0_eq : (box28249_9_gram9_right.bind (run row28249Orientation.signs 4 0x9743703232707320)) = box28249_9_gram11_run0 := by decide +kernel

private theorem box28249_9_gram11_run : box28249_9_gram9_right.bind (run row28249Orientation.signs 4 0x9743703232707320) = box28249_9_gram11_run0 :=
  box28249_9_gram11_run0_eq

private def box28249_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram11_run0 0 0 0 10 (-107764894710771) false).map Grid.toRows)
private def box28249_9_gram11_left : Option (Grid 12) := box28249_9_gram11_leftRows.map Grid.ofRows
private theorem box28249_9_gram11_left_eq : splitChild? row28249Orientation.signs box28249_9_gram11_run0 0 0 0 10 (-107764894710771) false = box28249_9_gram11_left := by decide +kernel

private def box28249_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram11_run0 0 0 0 10 (-107764894710771) true).map Grid.toRows)
private def box28249_9_gram11_right : Option (Grid 12) := box28249_9_gram11_rightRows.map Grid.ofRows
private theorem box28249_9_gram11_right_eq : splitChild? row28249Orientation.signs box28249_9_gram11_run0 0 0 0 10 (-107764894710771) true = box28249_9_gram11_right := by decide +kernel

private def box28249_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram11_left.bind (run row28249Orientation.signs 19 0xa382703282a132a0a190a970a270974021302173703232a07140a320a38282a032a0a370a270))).map Grid.toRows)
private def box28249_9_gram12_run0 : Option (Grid 12) := box28249_9_gram12_run0Rows.map Grid.ofRows
private theorem box28249_9_gram12_run0_eq : (box28249_9_gram11_left.bind (run row28249Orientation.signs 19 0xa382703282a132a0a190a970a270974021302173703232a07140a320a38282a032a0a370a270)) = box28249_9_gram12_run0 := by decide +kernel

private theorem box28249_9_gram12_run : box28249_9_gram11_left.bind (run row28249Orientation.signs 19 0xa382703282a132a0a190a970a270974021302173703232a07140a320a38282a032a0a370a270) = box28249_9_gram12_run0 :=
  box28249_9_gram12_run0_eq

private def box28249_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram12_run0 0 0 0 10 (-120235320009696) false).map Grid.toRows)
private def box28249_9_gram12_left : Option (Grid 12) := box28249_9_gram12_leftRows.map Grid.ofRows
private theorem box28249_9_gram12_left_eq : splitChild? row28249Orientation.signs box28249_9_gram12_run0 0 0 0 10 (-120235320009696) false = box28249_9_gram12_left := by decide +kernel

private def box28249_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram12_run0 0 0 0 10 (-120235320009696) true).map Grid.toRows)
private def box28249_9_gram12_right : Option (Grid 12) := box28249_9_gram12_rightRows.map Grid.ofRows
private theorem box28249_9_gram12_right_eq : splitChild? row28249Orientation.signs box28249_9_gram12_run0 0 0 0 10 (-120235320009696) true = box28249_9_gram12_right := by decide +kernel

private def box28249_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram12_left.bind (run row28249Orientation.signs 27 0x807480a38493703287a1879198a032a0a1907190a9709740a2308130a320718487a380a3a983a273a382703282a132a0a270a130a320))).map Grid.toRows)
private def box28249_9_gram13_run0 : Option (Grid 12) := box28249_9_gram13_run0Rows.map Grid.ofRows
private theorem box28249_9_gram13_run0_eq : (box28249_9_gram12_left.bind (run row28249Orientation.signs 27 0x807480a38493703287a1879198a032a0a1907190a9709740a2308130a320718487a380a3a983a273a382703282a132a0a270a130a320)) = box28249_9_gram13_run0 := by decide +kernel

private theorem box28249_9_gram13_run : box28249_9_gram12_left.bind (run row28249Orientation.signs 27 0x807480a38493703287a1879198a032a0a1907190a9709740a2308130a320718487a380a3a983a273a382703282a132a0a270a130a320) = box28249_9_gram13_run0 :=
  box28249_9_gram13_run0_eq

def box28249_9_gram13 : Tree 12 := .close 27 0x807480a38493703287a1879198a032a0a1907190a9709740a2308130a320718487a380a3a983a273a382703282a132a0a270a130a320
private theorem box28249_9_gram13_checked : box28249_9_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram13_run (by decide +kernel)

private def box28249_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram12_right.bind (run row28249Orientation.signs 26 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a230a320b0a880a3a983a382703282a1ba8132a0a190a270))).map Grid.toRows)
private def box28249_9_gram14_run0 : Option (Grid 12) := box28249_9_gram14_run0Rows.map Grid.ofRows
private theorem box28249_9_gram14_run0_eq : (box28249_9_gram12_right.bind (run row28249Orientation.signs 26 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a230a320b0a880a3a983a382703282a1ba8132a0a190a270)) = box28249_9_gram14_run0 := by decide +kernel

private theorem box28249_9_gram14_run : box28249_9_gram12_right.bind (run row28249Orientation.signs 26 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a230a320b0a880a3a983a382703282a1ba8132a0a190a270) = box28249_9_gram14_run0 :=
  box28249_9_gram14_run0_eq

def box28249_9_gram14 : Tree 12 := .close 26 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a230a320b0a880a3a983a382703282a1ba8132a0a190a270
private theorem box28249_9_gram14_checked : box28249_9_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box28249_9_gram14_run (by decide +kernel)

def box28249_9_gram12 : Tree 12 := .split 19 0xa382703282a132a0a190a970a270974021302173703232a07140a320a38282a032a0a370a270 0 10 (-120235320009696) box28249_9_gram13 box28249_9_gram14
private theorem box28249_9_gram12_checked : box28249_9_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box28249_9_gram12_run box28249_9_gram12_left_eq box28249_9_gram12_right_eq box28249_9_gram13_checked box28249_9_gram14_checked

private def box28249_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram11_right.bind (run row28249Orientation.signs 7 0xa382703232a0a38282a0a2709740))).map Grid.toRows)
private def box28249_9_gram15_run0 : Option (Grid 12) := box28249_9_gram15_run0Rows.map Grid.ofRows
private theorem box28249_9_gram15_run0_eq : (box28249_9_gram11_right.bind (run row28249Orientation.signs 7 0xa382703232a0a38282a0a2709740)) = box28249_9_gram15_run0 := by decide +kernel

private theorem box28249_9_gram15_run : box28249_9_gram11_right.bind (run row28249Orientation.signs 7 0xa382703232a0a38282a0a2709740) = box28249_9_gram15_run0 :=
  box28249_9_gram15_run0_eq

private def box28249_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram15_run0 0 0 0 10 (-95294469411847) false).map Grid.toRows)
private def box28249_9_gram15_left : Option (Grid 12) := box28249_9_gram15_leftRows.map Grid.ofRows
private theorem box28249_9_gram15_left_eq : splitChild? row28249Orientation.signs box28249_9_gram15_run0 0 0 0 10 (-95294469411847) false = box28249_9_gram15_left := by decide +kernel

private def box28249_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram15_run0 0 0 0 10 (-95294469411847) true).map Grid.toRows)
private def box28249_9_gram15_right : Option (Grid 12) := box28249_9_gram15_rightRows.map Grid.ofRows
private theorem box28249_9_gram15_right_eq : splitChild? row28249Orientation.signs box28249_9_gram15_run0 0 0 0 10 (-95294469411847) true = box28249_9_gram15_right := by decide +kernel

private def box28249_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram15_left.bind (run row28249Orientation.signs 30 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a320951050a9b0a880a3a983a3827032ba8182a032a0a270a940a430a130a320))).map Grid.toRows)
private def box28249_9_gram16_run0 : Option (Grid 12) := box28249_9_gram16_run0Rows.map Grid.ofRows
private theorem box28249_9_gram16_run0_eq : (box28249_9_gram15_left.bind (run row28249Orientation.signs 30 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a320951050a9b0a880a3a983a3827032ba8182a032a0a270a940a430a130a320)) = box28249_9_gram16_run0 := by decide +kernel

private theorem box28249_9_gram16_run : box28249_9_gram15_left.bind (run row28249Orientation.signs 30 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a320951050a9b0a880a3a983a3827032ba8182a032a0a270a940a430a130a320) = box28249_9_gram16_run0 :=
  box28249_9_gram16_run0_eq

def box28249_9_gram16 : Tree 12 := .close 30 0xb2a8b296b9a595a382a3a983a38292a082a032a0ba90a970a2709740a320951050a9b0a880a3a983a3827032ba8182a032a0a270a940a430a130a320
private theorem box28249_9_gram16_checked : box28249_9_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram16_run (by decide +kernel)

private def box28249_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram15_right.bind (run row28249Orientation.signs 32 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983b9a195a182a1957192a032a0ba90a1907190a970a270a94097407140a430a1302130a3209510b0a8b1a575a3a382703250a1ba8182a032a0a190a970a370a270))).map Grid.toRows)
private def box28249_9_gram17_run0 : Option (Grid 12) := box28249_9_gram17_run0Rows.map Grid.ofRows
private theorem box28249_9_gram17_run0_eq : (box28249_9_gram15_right.bind (run row28249Orientation.signs 32 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983b9a195a182a1957192a032a0ba90a1907190a970a270a94097407140a430a1302130a3209510b0a8b1a575a3a382703250a1ba8182a032a0a190a970a370a270)) = box28249_9_gram17_run0 := by decide +kernel

private def box28249_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram17_run0.bind (run row28249Orientation.signs 17 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983))).map Grid.toRows)
private def box28249_9_gram17_run32 : Option (Grid 12) := box28249_9_gram17_run32Rows.map Grid.ofRows
private theorem box28249_9_gram17_run32_eq : (box28249_9_gram17_run0.bind (run row28249Orientation.signs 17 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983)) = box28249_9_gram17_run32 := by decide +kernel

private theorem box28249_9_gram17_run : box28249_9_gram15_right.bind (run row28249Orientation.signs 49 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983b9a195a182a1957192a032a0ba90a1907190a970a270a94097407140a430a1302130a3209510b0a8b1a575a3a382703250a1ba8182a032a0a190a970a370a270) = box28249_9_gram17_run32 :=
  run_from_eq row28249Orientation.signs 32 17 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983b9a195a182a1957192a032a0ba90a1907190a970a270a94097407140a430a1302130a3209510b0a8b1a575a3a382703250a1ba8182a032a0a190a970a370a270 box28249_9_gram17_run0_eq (box28249_9_gram17_run32_eq)

def box28249_9_gram17 : Tree 12 := .close 49 0xb382b37282b1b7a182a1ba2132a02130a2b8b2a8b296b9a5b7a5b1a573947194a983b9a195a182a1957192a032a0ba90a1907190a970a270a94097407140a430a1302130a3209510b0a8b1a575a3a382703250a1ba8182a032a0a190a970a370a270
private theorem box28249_9_gram17_checked : box28249_9_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box28249_9_gram17_run (by decide +kernel)

def box28249_9_gram15 : Tree 12 := .split 7 0xa382703232a0a38282a0a2709740 0 10 (-95294469411847) box28249_9_gram16 box28249_9_gram17
private theorem box28249_9_gram15_checked : box28249_9_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram15_run box28249_9_gram15_left_eq box28249_9_gram15_right_eq box28249_9_gram16_checked box28249_9_gram17_checked

def box28249_9_gram11 : Tree 12 := .split 4 0x9743703232707320 0 10 (-107764894710771) box28249_9_gram12 box28249_9_gram15
private theorem box28249_9_gram11_checked : box28249_9_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram11_run box28249_9_gram11_left_eq box28249_9_gram11_right_eq box28249_9_gram12_checked box28249_9_gram15_checked

def box28249_9_gram9 : Tree 12 := .split 0 0x0 0 7 (108052213341001) box28249_9_gram10 box28249_9_gram11
private theorem box28249_9_gram9_checked : box28249_9_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram9_run box28249_9_gram9_left_eq box28249_9_gram9_right_eq box28249_9_gram10_checked box28249_9_gram11_checked

def box28249_9_gram3 : Tree 12 := .split 2 0x70323270 0 10 (-132705745308620) box28249_9_gram4 box28249_9_gram9
private theorem box28249_9_gram3_checked : box28249_9_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram3_run box28249_9_gram3_left_eq box28249_9_gram3_right_eq box28249_9_gram4_checked box28249_9_gram9_checked

def box28249_9_gram1 : Tree 12 := .split 4 0xa091a981a190a981 0 7 (80480235959032) box28249_9_gram2 box28249_9_gram3
private theorem box28249_9_gram1_checked : box28249_9_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_9_gram1_run box28249_9_gram1_left_eq box28249_9_gram1_right_eq box28249_9_gram2_checked box28249_9_gram3_checked

private def box28249_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_9_gram18_run0 : Option (Grid 12) := box28249_9_gram18_run0Rows.map Grid.ofRows
private theorem box28249_9_gram18_run0_eq : (box28249_9_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_9_gram18_run0 := by decide +kernel

private theorem box28249_9_gram18_run : box28249_9_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_9_gram18_run0 :=
  box28249_9_gram18_run0_eq

private def box28249_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram18_run0 0 0 0 7 (80480235959032) false).map Grid.toRows)
private def box28249_9_gram18_left : Option (Grid 12) := box28249_9_gram18_leftRows.map Grid.ofRows
private theorem box28249_9_gram18_left_eq : splitChild? row28249Orientation.signs box28249_9_gram18_run0 0 0 0 7 (80480235959032) false = box28249_9_gram18_left := by decide +kernel

private def box28249_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram18_run0 0 0 0 7 (80480235959032) true).map Grid.toRows)
private def box28249_9_gram18_right : Option (Grid 12) := box28249_9_gram18_rightRows.map Grid.ofRows
private theorem box28249_9_gram18_right_eq : splitChild? row28249Orientation.signs box28249_9_gram18_run0 0 0 0 7 (80480235959032) true = box28249_9_gram18_right := by decide +kernel

private def box28249_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram18_left.bind (run row28249Orientation.signs 8 0xb0515091b78187939573a97097407130))).map Grid.toRows)
private def box28249_9_gram19_run0 : Option (Grid 12) := box28249_9_gram19_run0Rows.map Grid.ofRows
private theorem box28249_9_gram19_run0_eq : (box28249_9_gram18_left.bind (run row28249Orientation.signs 8 0xb0515091b78187939573a97097407130)) = box28249_9_gram19_run0 := by decide +kernel

private theorem box28249_9_gram19_run : box28249_9_gram18_left.bind (run row28249Orientation.signs 8 0xb0515091b78187939573a97097407130) = box28249_9_gram19_run0 :=
  box28249_9_gram19_run0_eq

private def box28249_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram19_run0 0 0 0 10 (-32460331996426) false).map Grid.toRows)
private def box28249_9_gram19_left : Option (Grid 12) := box28249_9_gram19_leftRows.map Grid.ofRows
private theorem box28249_9_gram19_left_eq : splitChild? row28249Orientation.signs box28249_9_gram19_run0 0 0 0 10 (-32460331996426) false = box28249_9_gram19_left := by decide +kernel

private def box28249_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram19_run0 0 0 0 10 (-32460331996426) true).map Grid.toRows)
private def box28249_9_gram19_right : Option (Grid 12) := box28249_9_gram19_rightRows.map Grid.ofRows
private theorem box28249_9_gram19_right_eq : splitChild? row28249Orientation.signs box28249_9_gram19_run0 0 0 0 10 (-32460331996426) true = box28249_9_gram19_right := by decide +kernel

private def box28249_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram19_left.bind (run row28249Orientation.signs 6 0xa083a37073a8a083a390a970))).map Grid.toRows)
private def box28249_9_gram20_run0 : Option (Grid 12) := box28249_9_gram20_run0Rows.map Grid.ofRows
private theorem box28249_9_gram20_run0_eq : (box28249_9_gram19_left.bind (run row28249Orientation.signs 6 0xa083a37073a8a083a390a970)) = box28249_9_gram20_run0 := by decide +kernel

private theorem box28249_9_gram20_run : box28249_9_gram19_left.bind (run row28249Orientation.signs 6 0xa083a37073a8a083a390a970) = box28249_9_gram20_run0 :=
  box28249_9_gram20_run0_eq

def box28249_9_gram20 : Tree 12 := .close 6 0xa083a37073a8a083a390a970
private theorem box28249_9_gram20_checked : box28249_9_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram20_run (by decide +kernel)

private def box28249_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram19_right.bind (run row28249Orientation.signs 19 0x98b1b98198308130b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a940a340))).map Grid.toRows)
private def box28249_9_gram21_run0 : Option (Grid 12) := box28249_9_gram21_run0Rows.map Grid.ofRows
private theorem box28249_9_gram21_run0_eq : (box28249_9_gram19_right.bind (run row28249Orientation.signs 19 0x98b1b98198308130b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a940a340)) = box28249_9_gram21_run0 := by decide +kernel

private theorem box28249_9_gram21_run : box28249_9_gram19_right.bind (run row28249Orientation.signs 19 0x98b1b98198308130b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a940a340) = box28249_9_gram21_run0 :=
  box28249_9_gram21_run0_eq

def box28249_9_gram21 : Tree 12 := .close 19 0x98b1b98198308130b1a5ba90a190b97098408430b7a8b0a887a380a3a983ba81a190a940a340
private theorem box28249_9_gram21_checked : box28249_9_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_9_gram21_run (by decide +kernel)

def box28249_9_gram19 : Tree 12 := .split 8 0xb0515091b78187939573a97097407130 0 10 (-32460331996426) box28249_9_gram20 box28249_9_gram21
private theorem box28249_9_gram19_checked : box28249_9_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box28249_9_gram19_run box28249_9_gram19_left_eq box28249_9_gram19_right_eq box28249_9_gram20_checked box28249_9_gram21_checked

private def box28249_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram18_right.bind (run row28249Orientation.signs 4 0x9740703232707032))).map Grid.toRows)
private def box28249_9_gram22_run0 : Option (Grid 12) := box28249_9_gram22_run0Rows.map Grid.ofRows
private theorem box28249_9_gram22_run0_eq : (box28249_9_gram18_right.bind (run row28249Orientation.signs 4 0x9740703232707032)) = box28249_9_gram22_run0 := by decide +kernel

private theorem box28249_9_gram22_run : box28249_9_gram18_right.bind (run row28249Orientation.signs 4 0x9740703232707032) = box28249_9_gram22_run0 :=
  box28249_9_gram22_run0_eq

private def box28249_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram22_run0 0 0 0 10 (-32460331996426) false).map Grid.toRows)
private def box28249_9_gram22_left : Option (Grid 12) := box28249_9_gram22_leftRows.map Grid.ofRows
private theorem box28249_9_gram22_left_eq : splitChild? row28249Orientation.signs box28249_9_gram22_run0 0 0 0 10 (-32460331996426) false = box28249_9_gram22_left := by decide +kernel

private def box28249_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram22_run0 0 0 0 10 (-32460331996426) true).map Grid.toRows)
private def box28249_9_gram22_right : Option (Grid 12) := box28249_9_gram22_rightRows.map Grid.ofRows
private theorem box28249_9_gram22_right_eq : splitChild? row28249Orientation.signs box28249_9_gram22_run0 0 0 0 10 (-32460331996426) true = box28249_9_gram22_right := by decide +kernel

private def box28249_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram22_left.bind (run row28249Orientation.signs 2 0xb0a8a430))).map Grid.toRows)
private def box28249_9_gram23_run0 : Option (Grid 12) := box28249_9_gram23_run0Rows.map Grid.ofRows
private theorem box28249_9_gram23_run0_eq : (box28249_9_gram22_left.bind (run row28249Orientation.signs 2 0xb0a8a430)) = box28249_9_gram23_run0 := by decide +kernel

private theorem box28249_9_gram23_run : box28249_9_gram22_left.bind (run row28249Orientation.signs 2 0xb0a8a430) = box28249_9_gram23_run0 :=
  box28249_9_gram23_run0_eq

private def box28249_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram23_run0 0 0 0 7 (108052213341001) false).map Grid.toRows)
private def box28249_9_gram23_left : Option (Grid 12) := box28249_9_gram23_leftRows.map Grid.ofRows
private theorem box28249_9_gram23_left_eq : splitChild? row28249Orientation.signs box28249_9_gram23_run0 0 0 0 7 (108052213341001) false = box28249_9_gram23_left := by decide +kernel

private def box28249_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram23_run0 0 0 0 7 (108052213341001) true).map Grid.toRows)
private def box28249_9_gram23_right : Option (Grid 12) := box28249_9_gram23_rightRows.map Grid.ofRows
private theorem box28249_9_gram23_right_eq : splitChild? row28249Orientation.signs box28249_9_gram23_run0 0 0 0 7 (108052213341001) true = box28249_9_gram23_right := by decide +kernel

private def box28249_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram23_left.bind (run row28249Orientation.signs 32 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a86397609787a38793b0627632b7816397609773947194879392737692ba81a190a970a470a37092703270974073407140))).map Grid.toRows)
private def box28249_9_gram24_run0 : Option (Grid 12) := box28249_9_gram24_run0Rows.map Grid.ofRows
private theorem box28249_9_gram24_run0_eq : (box28249_9_gram23_left.bind (run row28249Orientation.signs 32 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a86397609787a38793b0627632b7816397609773947194879392737692ba81a190a970a470a37092703270974073407140)) = box28249_9_gram24_run0 := by decide +kernel

private def box28249_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram24_run0.bind (run row28249Orientation.signs 32 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a86397))).map Grid.toRows)
private def box28249_9_gram24_run32 : Option (Grid 12) := box28249_9_gram24_run32Rows.map Grid.ofRows
private theorem box28249_9_gram24_run32_eq : (box28249_9_gram24_run0.bind (run row28249Orientation.signs 32 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a86397)) = box28249_9_gram24_run32 := by decide +kernel

private def box28249_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram24_run32.bind (run row28249Orientation.signs 31 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796))).map Grid.toRows)
private def box28249_9_gram24_run64 : Option (Grid 12) := box28249_9_gram24_run64Rows.map Grid.ofRows
private theorem box28249_9_gram24_run64_eq : (box28249_9_gram24_run32.bind (run row28249Orientation.signs 31 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796)) = box28249_9_gram24_run64 := by decide +kernel

private theorem box28249_9_gram24_run : box28249_9_gram23_left.bind (run row28249Orientation.signs 95 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a86397609787a38793b0627632b7816397609773947194879392737692ba81a190a970a470a37092703270974073407140) = box28249_9_gram24_run64 :=
  run_from_eq row28249Orientation.signs 32 63 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a86397609787a38793b0627632b7816397609773947194879392737692ba81a190a970a470a37092703270974073407140 box28249_9_gram24_run0_eq (run_from_eq row28249Orientation.signs 32 31 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a86397 box28249_9_gram24_run32_eq (box28249_9_gram24_run64_eq))

def box28249_9_gram24 : Tree 12 := .close 95 0xa197a1b5b1a5ba84b184a9b0b4a0ba90b490b072b7a8b796b296b0627632ba71b971b7a863976097b1a57632ba71b7a86397b796b1a5ba71b971b7a8b796b1a57632ba71b971b7a86397b796b1a57632b971ba90b7a86397b1a5b0627632b481b971ba90b7a863976097b796b1a5b0627632b971ba90b790b970b7a863976097b796b1a5b0627632ba90b970b7a86397609787a38793b0627632b7816397609773947194879392737692ba81a190a970a470a37092703270974073407140
private theorem box28249_9_gram24_checked : box28249_9_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram24_run (by decide +kernel)

private def box28249_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram23_right.bind (run row28249Orientation.signs 2 0xa3707320))).map Grid.toRows)
private def box28249_9_gram25_run0 : Option (Grid 12) := box28249_9_gram25_run0Rows.map Grid.ofRows
private theorem box28249_9_gram25_run0_eq : (box28249_9_gram23_right.bind (run row28249Orientation.signs 2 0xa3707320)) = box28249_9_gram25_run0 := by decide +kernel

private theorem box28249_9_gram25_run : box28249_9_gram23_right.bind (run row28249Orientation.signs 2 0xa3707320) = box28249_9_gram25_run0 :=
  box28249_9_gram25_run0_eq

private def box28249_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram25_run0 0 0 0 10 (-57642188054674) false).map Grid.toRows)
private def box28249_9_gram25_left : Option (Grid 12) := box28249_9_gram25_leftRows.map Grid.ofRows
private theorem box28249_9_gram25_left_eq : splitChild? row28249Orientation.signs box28249_9_gram25_run0 0 0 0 10 (-57642188054674) false = box28249_9_gram25_left := by decide +kernel

private def box28249_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_9_gram25_run0 0 0 0 10 (-57642188054674) true).map Grid.toRows)
private def box28249_9_gram25_right : Option (Grid 12) := box28249_9_gram25_rightRows.map Grid.ofRows
private theorem box28249_9_gram25_right_eq : splitChild? row28249Orientation.signs box28249_9_gram25_run0 0 0 0 10 (-57642188054674) true = box28249_9_gram25_right := by decide +kernel

private def box28249_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram25_left.bind (run row28249Orientation.signs 32 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130a62063976097b296b1a573947692b9a1ba90a1907190a970a2709740b0a8b1a580a397437032ba8192a032a0a190a970a370a270974073407632703232a0a270))).map Grid.toRows)
private def box28249_9_gram26_run0 : Option (Grid 12) := box28249_9_gram26_run0Rows.map Grid.ofRows
private theorem box28249_9_gram26_run0_eq : (box28249_9_gram25_left.bind (run row28249Orientation.signs 32 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130a62063976097b296b1a573947692b9a1ba90a1907190a970a2709740b0a8b1a580a397437032ba8192a032a0a190a970a370a270974073407632703232a0a270)) = box28249_9_gram26_run0 := by decide +kernel

private def box28249_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram26_run0.bind (run row28249Orientation.signs 27 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130))).map Grid.toRows)
private def box28249_9_gram26_run32 : Option (Grid 12) := box28249_9_gram26_run32Rows.map Grid.ofRows
private theorem box28249_9_gram26_run32_eq : (box28249_9_gram26_run0.bind (run row28249Orientation.signs 27 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130)) = box28249_9_gram26_run32 := by decide +kernel

private theorem box28249_9_gram26_run : box28249_9_gram25_left.bind (run row28249Orientation.signs 59 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130a62063976097b296b1a573947692b9a1ba90a1907190a970a2709740b0a8b1a580a397437032ba8192a032a0a190a970a370a270974073407632703232a0a270) = box28249_9_gram26_run32 :=
  run_from_eq row28249Orientation.signs 32 27 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130a62063976097b296b1a573947692b9a1ba90a1907190a970a2709740b0a8b1a580a397437032ba8192a032a0a190a970a370a270974073407632703232a0a270 box28249_9_gram26_run0_eq (box28249_9_gram26_run32_eq)

def box28249_9_gram26 : Tree 12 := .close 59 0xb2a3ba83a273a3b2b3a2b382ba3282b182a032a0a3b8b3a8ba96b296a6b5b1a5b98365732173b3a2a632763275a1ba2192a071402130a62063976097b296b1a573947692b9a1ba90a1907190a970a2709740b0a8b1a580a397437032ba8192a032a0a190a970a370a270974073407632703232a0a270
private theorem box28249_9_gram26_checked : box28249_9_gram26.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box28249_9_gram26_run (by decide +kernel)

private def box28249_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram25_right.bind (run row28249Orientation.signs 29 0x21b8b296b9a5b1a52173b9a092a0ba90a1907190a97082709740823021309510b0a887a380a350a37032ba8187a032a0a370a270a940a430a130))).map Grid.toRows)
private def box28249_9_gram27_run0 : Option (Grid 12) := box28249_9_gram27_run0Rows.map Grid.ofRows
private theorem box28249_9_gram27_run0_eq : (box28249_9_gram25_right.bind (run row28249Orientation.signs 29 0x21b8b296b9a5b1a52173b9a092a0ba90a1907190a97082709740823021309510b0a887a380a350a37032ba8187a032a0a370a270a940a430a130)) = box28249_9_gram27_run0 := by decide +kernel

private theorem box28249_9_gram27_run : box28249_9_gram25_right.bind (run row28249Orientation.signs 29 0x21b8b296b9a5b1a52173b9a092a0ba90a1907190a97082709740823021309510b0a887a380a350a37032ba8187a032a0a370a270a940a430a130) = box28249_9_gram27_run0 :=
  box28249_9_gram27_run0_eq

def box28249_9_gram27 : Tree 12 := .close 29 0x21b8b296b9a5b1a52173b9a092a0ba90a1907190a97082709740823021309510b0a887a380a350a37032ba8187a032a0a370a270a940a430a130
private theorem box28249_9_gram27_checked : box28249_9_gram27.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box28249_9_gram27_run (by decide +kernel)

def box28249_9_gram25 : Tree 12 := .split 2 0xa3707320 0 10 (-57642188054674) box28249_9_gram26 box28249_9_gram27
private theorem box28249_9_gram25_checked : box28249_9_gram25.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram25_run box28249_9_gram25_left_eq box28249_9_gram25_right_eq box28249_9_gram26_checked box28249_9_gram27_checked

def box28249_9_gram23 : Tree 12 := .split 2 0xb0a8a430 0 7 (108052213341001) box28249_9_gram24 box28249_9_gram25
private theorem box28249_9_gram23_checked : box28249_9_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box28249_9_gram23_run box28249_9_gram23_left_eq box28249_9_gram23_right_eq box28249_9_gram24_checked box28249_9_gram25_checked

private def box28249_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram22_right.bind (run row28249Orientation.signs 32 0xb094b0848493b091b481b081b971b45171409830b7a8b1a57194709487a3849354a1b78197a087a073a0ba90a190a9409840a34084308130b0a880a3ba81a190a970a470a370a940a430a130))).map Grid.toRows)
private def box28249_9_gram28_run0 : Option (Grid 12) := box28249_9_gram28_run0Rows.map Grid.ofRows
private theorem box28249_9_gram28_run0_eq : (box28249_9_gram22_right.bind (run row28249Orientation.signs 32 0xb094b0848493b091b481b081b971b45171409830b7a8b1a57194709487a3849354a1b78197a087a073a0ba90a190a9409840a34084308130b0a880a3ba81a190a970a470a370a940a430a130)) = box28249_9_gram28_run0 := by decide +kernel

private def box28249_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_9_gram28_run0.bind (run row28249Orientation.signs 6 0xb094b0848493b091b481b081))).map Grid.toRows)
private def box28249_9_gram28_run32 : Option (Grid 12) := box28249_9_gram28_run32Rows.map Grid.ofRows
private theorem box28249_9_gram28_run32_eq : (box28249_9_gram28_run0.bind (run row28249Orientation.signs 6 0xb094b0848493b091b481b081)) = box28249_9_gram28_run32 := by decide +kernel

private theorem box28249_9_gram28_run : box28249_9_gram22_right.bind (run row28249Orientation.signs 38 0xb094b0848493b091b481b081b971b45171409830b7a8b1a57194709487a3849354a1b78197a087a073a0ba90a190a9409840a34084308130b0a880a3ba81a190a970a470a370a940a430a130) = box28249_9_gram28_run32 :=
  run_from_eq row28249Orientation.signs 32 6 0xb094b0848493b091b481b081b971b45171409830b7a8b1a57194709487a3849354a1b78197a087a073a0ba90a190a9409840a34084308130b0a880a3ba81a190a970a470a370a940a430a130 box28249_9_gram28_run0_eq (box28249_9_gram28_run32_eq)

def box28249_9_gram28 : Tree 12 := .close 38 0xb094b0848493b091b481b081b971b45171409830b7a8b1a57194709487a3849354a1b78197a087a073a0ba90a190a9409840a34084308130b0a880a3ba81a190a970a470a370a940a430a130
private theorem box28249_9_gram28_checked : box28249_9_gram28.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box28249_9_gram28_run (by decide +kernel)

def box28249_9_gram22 : Tree 12 := .split 4 0x9740703232707032 0 10 (-32460331996426) box28249_9_gram23 box28249_9_gram28
private theorem box28249_9_gram22_checked : box28249_9_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram22_run box28249_9_gram22_left_eq box28249_9_gram22_right_eq box28249_9_gram23_checked box28249_9_gram28_checked

def box28249_9_gram18 : Tree 12 := .split 1 0xa930 0 7 (80480235959032) box28249_9_gram19 box28249_9_gram22
private theorem box28249_9_gram18_checked : box28249_9_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_9_gram18_run box28249_9_gram18_left_eq box28249_9_gram18_right_eq box28249_9_gram19_checked box28249_9_gram22_checked

def box28249_9_gram0 : Tree 12 := .split 5 0x6390a083904395318230 0 10 (-82824044112922) box28249_9_gram1 box28249_9_gram18
private theorem box28249_9_gram0_checked : box28249_9_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_9_start = true :=
  Tree.checkToFrom_split_eq box28249_9_gram0_run box28249_9_gram0_left_eq box28249_9_gram0_right_eq box28249_9_gram1_checked box28249_9_gram18_checked

def box28249_9 : CoherenceTree 12 := .box box28249_9_gram0

theorem box28249_9_checked : box28249_9.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box28249_9_gram0)
    box28249_9_start_eq box28249_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
