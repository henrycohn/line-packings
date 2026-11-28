module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22006_7_start : Option (Grid 12) := box22006_7_startRows.map Grid.ofRows
private theorem box22006_7_start_eq : (some (angleStart row22006Pattern row22006Cuts (207112806300908, 207482242207841))) = box22006_7_start := by decide +kernel

private def box22006_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_start.bind (run row22006Orientation.signs 13 0x2153805150212130321021532130321073852153b68194602130))).map Grid.toRows)
private def box22006_7_gram0_run0 : Option (Grid 12) := box22006_7_gram0_run0Rows.map Grid.ofRows
private theorem box22006_7_gram0_run0_eq : (box22006_7_start.bind (run row22006Orientation.signs 13 0x2153805150212130321021532130321073852153b68194602130)) = box22006_7_gram0_run0 := by decide +kernel

private theorem box22006_7_gram0_run : box22006_7_start.bind (run row22006Orientation.signs 13 0x2153805150212130321021532130321073852153b68194602130) = box22006_7_gram0_run0 :=
  box22006_7_gram0_run0_eq

private def box22006_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram0_run0 0 0 7 11 (-115399824534878) false).map Grid.toRows)
private def box22006_7_gram0_left : Option (Grid 12) := box22006_7_gram0_leftRows.map Grid.ofRows
private theorem box22006_7_gram0_left_eq : splitChild? row22006Orientation.signs box22006_7_gram0_run0 0 0 7 11 (-115399824534878) false = box22006_7_gram0_left := by decide +kernel

private def box22006_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram0_run0 0 0 7 11 (-115399824534878) true).map Grid.toRows)
private def box22006_7_gram0_right : Option (Grid 12) := box22006_7_gram0_rightRows.map Grid.ofRows
private theorem box22006_7_gram0_right_eq : splitChild? row22006Orientation.signs box22006_7_gram0_run0 0 0 7 11 (-115399824534878) true = box22006_7_gram0_right := by decide +kernel

private def box22006_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram0_left.bind (run row22006Orientation.signs 32 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b3874276b2757064215375327032213074203210a397a387706471832153703274902130321073b8b762713270322130321074ba73b895b7b397b275215321303210))).map Grid.toRows)
private def box22006_7_gram1_run0 : Option (Grid 12) := box22006_7_gram1_run0Rows.map Grid.ofRows
private theorem box22006_7_gram1_run0_eq : (box22006_7_gram0_left.bind (run row22006Orientation.signs 32 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b3874276b2757064215375327032213074203210a397a387706471832153703274902130321073b8b762713270322130321074ba73b895b7b397b275215321303210)) = box22006_7_gram1_run0 := by decide +kernel

private def box22006_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram1_run0.bind (run row22006Orientation.signs 32 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b387))).map Grid.toRows)
private def box22006_7_gram1_run32 : Option (Grid 12) := box22006_7_gram1_run32Rows.map Grid.ofRows
private theorem box22006_7_gram1_run32_eq : (box22006_7_gram1_run0.bind (run row22006Orientation.signs 32 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b387)) = box22006_7_gram1_run32 := by decide +kernel

private def box22006_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram1_run32.bind (run row22006Orientation.signs 29 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a19742769175719460727042946074204276917571946072))).map Grid.toRows)
private def box22006_7_gram1_run64 : Option (Grid 12) := box22006_7_gram1_run64Rows.map Grid.ofRows
private theorem box22006_7_gram1_run64_eq : (box22006_7_gram1_run32.bind (run row22006Orientation.signs 29 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a19742769175719460727042946074204276917571946072)) = box22006_7_gram1_run64 := by decide +kernel

private theorem box22006_7_gram1_run : box22006_7_gram0_left.bind (run row22006Orientation.signs 93 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b3874276b2757064215375327032213074203210a397a387706471832153703274902130321073b8b762713270322130321074ba73b895b7b397b275215321303210) = box22006_7_gram1_run64 :=
  run_from_eq row22006Orientation.signs 32 61 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b3874276b2757064215375327032213074203210a397a387706471832153703274902130321073b8b762713270322130321074ba73b895b7b397b275215321303210 box22006_7_gram1_run0_eq (run_from_eq row22006Orientation.signs 32 29 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b387 box22006_7_gram1_run32_eq (box22006_7_gram1_run64_eq))

private def box22006_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram1_run64 0 0 6 11 (62869423899723) false).map Grid.toRows)
private def box22006_7_gram1_left : Option (Grid 12) := box22006_7_gram1_leftRows.map Grid.ofRows
private theorem box22006_7_gram1_left_eq : splitChild? row22006Orientation.signs box22006_7_gram1_run64 0 0 6 11 (62869423899723) false = box22006_7_gram1_left := by decide +kernel

private def box22006_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram1_run64 0 0 6 11 (62869423899723) true).map Grid.toRows)
private def box22006_7_gram1_right : Option (Grid 12) := box22006_7_gram1_rightRows.map Grid.ofRows
private theorem box22006_7_gram1_right_eq : splitChild? row22006Orientation.signs box22006_7_gram1_run64 0 0 6 11 (62869423899723) true = box22006_7_gram1_right := by decide +kernel

private def box22006_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram1_left.bind (run row22006Orientation.signs 8 0x7460742074ba607270427032b4603210))).map Grid.toRows)
private def box22006_7_gram2_run0 : Option (Grid 12) := box22006_7_gram2_run0Rows.map Grid.ofRows
private theorem box22006_7_gram2_run0_eq : (box22006_7_gram1_left.bind (run row22006Orientation.signs 8 0x7460742074ba607270427032b4603210)) = box22006_7_gram2_run0 := by decide +kernel

private theorem box22006_7_gram2_run : box22006_7_gram1_left.bind (run row22006Orientation.signs 8 0x7460742074ba607270427032b4603210) = box22006_7_gram2_run0 :=
  box22006_7_gram2_run0_eq

def box22006_7_gram2 : Tree 12 := .close 8 0x7460742074ba607270427032b4603210
private theorem box22006_7_gram2_checked : box22006_7_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram2_run (by decide +kernel)

private def box22006_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram1_right.bind (run row22006Orientation.signs 32 0x1063614343a26052a342658143615061635142b06130321063b965b7a3b761b7b4a774b6b396b096b2764276b17521a4719463726072b762b042704275327032b6909460213074203210))).map Grid.toRows)
private def box22006_7_gram3_run0 : Option (Grid 12) := box22006_7_gram3_run0Rows.map Grid.ofRows
private theorem box22006_7_gram3_run0_eq : (box22006_7_gram1_right.bind (run row22006Orientation.signs 32 0x1063614343a26052a342658143615061635142b06130321063b965b7a3b761b7b4a774b6b396b096b2764276b17521a4719463726072b762b042704275327032b6909460213074203210)) = box22006_7_gram3_run0 := by decide +kernel

private def box22006_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram3_run0.bind (run row22006Orientation.signs 5 0x1063614343a26052a342))).map Grid.toRows)
private def box22006_7_gram3_run32 : Option (Grid 12) := box22006_7_gram3_run32Rows.map Grid.ofRows
private theorem box22006_7_gram3_run32_eq : (box22006_7_gram3_run0.bind (run row22006Orientation.signs 5 0x1063614343a26052a342)) = box22006_7_gram3_run32 := by decide +kernel

private theorem box22006_7_gram3_run : box22006_7_gram1_right.bind (run row22006Orientation.signs 37 0x1063614343a26052a342658143615061635142b06130321063b965b7a3b761b7b4a774b6b396b096b2764276b17521a4719463726072b762b042704275327032b6909460213074203210) = box22006_7_gram3_run32 :=
  run_from_eq row22006Orientation.signs 32 5 0x1063614343a26052a342658143615061635142b06130321063b965b7a3b761b7b4a774b6b396b096b2764276b17521a4719463726072b762b042704275327032b6909460213074203210 box22006_7_gram3_run0_eq (box22006_7_gram3_run32_eq)

def box22006_7_gram3 : Tree 12 := .close 37 0x1063614343a26052a342658143615061635142b06130321063b965b7a3b761b7b4a774b6b396b096b2764276b17521a4719463726072b762b042704275327032b6909460213074203210
private theorem box22006_7_gram3_checked : box22006_7_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram3_run (by decide +kernel)

def box22006_7_gram1 : Tree 12 := .split 93 0x427621a4213074203210b4a7a1974276917521a471946072b042704294607420b4a7a197427691757194607270429460742042769175719460727042946074204276917571947064607294607420427691757194706460727420427691757064607274204276b2757064b08380736072b762753274203210b3874276b2757064215375327032213074203210a397a387706471832153703274902130321073b8b762713270322130321074ba73b895b7b397b275215321303210 6 11 (62869423899723) box22006_7_gram2 box22006_7_gram3
private theorem box22006_7_gram1_checked : box22006_7_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22006_7_gram1_run box22006_7_gram1_left_eq box22006_7_gram1_right_eq box22006_7_gram2_checked box22006_7_gram3_checked

private def box22006_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram0_right.bind (run row22006Orientation.signs 20 0x6372321082532153213032102153502121303210215321303210215321303210a8b7215321303210))).map Grid.toRows)
private def box22006_7_gram4_run0 : Option (Grid 12) := box22006_7_gram4_run0Rows.map Grid.ofRows
private theorem box22006_7_gram4_run0_eq : (box22006_7_gram0_right.bind (run row22006Orientation.signs 20 0x6372321082532153213032102153502121303210215321303210215321303210a8b7215321303210)) = box22006_7_gram4_run0 := by decide +kernel

private theorem box22006_7_gram4_run : box22006_7_gram0_right.bind (run row22006Orientation.signs 20 0x6372321082532153213032102153502121303210215321303210215321303210a8b7215321303210) = box22006_7_gram4_run0 :=
  box22006_7_gram4_run0_eq

private def box22006_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram4_run0 0 0 6 11 (98648326336693) false).map Grid.toRows)
private def box22006_7_gram4_left : Option (Grid 12) := box22006_7_gram4_leftRows.map Grid.ofRows
private theorem box22006_7_gram4_left_eq : splitChild? row22006Orientation.signs box22006_7_gram4_run0 0 0 6 11 (98648326336693) false = box22006_7_gram4_left := by decide +kernel

private def box22006_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram4_run0 0 0 6 11 (98648326336693) true).map Grid.toRows)
private def box22006_7_gram4_right : Option (Grid 12) := box22006_7_gram4_rightRows.map Grid.ofRows
private theorem box22006_7_gram4_right_eq : splitChild? row22006Orientation.signs box22006_7_gram4_run0 0 0 6 11 (98648326336693) true = box22006_7_gram4_right := by decide +kernel

private theorem box22006_7_gram5_run : box22006_7_gram4_left.bind (run row22006Orientation.signs 0 0x0) = box22006_7_gram4_left :=
  run_from_zero row22006Orientation.signs 0 box22006_7_gram4_left

private def box22006_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram4_left 0 0 7 11 (-69358615698396) false).map Grid.toRows)
private def box22006_7_gram5_left : Option (Grid 12) := box22006_7_gram5_leftRows.map Grid.ofRows
private theorem box22006_7_gram5_left_eq : splitChild? row22006Orientation.signs box22006_7_gram4_left 0 0 7 11 (-69358615698396) false = box22006_7_gram5_left := by decide +kernel

private def box22006_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram4_left 0 0 7 11 (-69358615698396) true).map Grid.toRows)
private def box22006_7_gram5_right : Option (Grid 12) := box22006_7_gram5_rightRows.map Grid.ofRows
private theorem box22006_7_gram5_right_eq : splitChild? row22006Orientation.signs box22006_7_gram4_left 0 0 7 11 (-69358615698396) true = box22006_7_gram5_right := by decide +kernel

private theorem box22006_7_gram6_run : box22006_7_gram5_left.bind (run row22006Orientation.signs 0 0x0) = box22006_7_gram5_left :=
  run_from_zero row22006Orientation.signs 0 box22006_7_gram5_left

private def box22006_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram5_left 0 0 6 11 (60982866599303) false).map Grid.toRows)
private def box22006_7_gram6_left : Option (Grid 12) := box22006_7_gram6_leftRows.map Grid.ofRows
private theorem box22006_7_gram6_left_eq : splitChild? row22006Orientation.signs box22006_7_gram5_left 0 0 6 11 (60982866599303) false = box22006_7_gram6_left := by decide +kernel

private def box22006_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram5_left 0 0 6 11 (60982866599303) true).map Grid.toRows)
private def box22006_7_gram6_right : Option (Grid 12) := box22006_7_gram6_rightRows.map Grid.ofRows
private theorem box22006_7_gram6_right_eq : splitChild? row22006Orientation.signs box22006_7_gram5_left 0 0 6 11 (60982866599303) true = box22006_7_gram6_right := by decide +kernel

private def box22006_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram6_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_7_gram7_run0 : Option (Grid 12) := box22006_7_gram7_run0Rows.map Grid.ofRows
private theorem box22006_7_gram7_run0_eq : (box22006_7_gram6_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_7_gram7_run0 := by decide +kernel

private theorem box22006_7_gram7_run : box22006_7_gram6_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_7_gram7_run0 :=
  box22006_7_gram7_run0_eq

private def box22006_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram7_run0 0 0 7 11 (-92379220116637) false).map Grid.toRows)
private def box22006_7_gram7_left : Option (Grid 12) := box22006_7_gram7_leftRows.map Grid.ofRows
private theorem box22006_7_gram7_left_eq : splitChild? row22006Orientation.signs box22006_7_gram7_run0 0 0 7 11 (-92379220116637) false = box22006_7_gram7_left := by decide +kernel

private def box22006_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram7_run0 0 0 7 11 (-92379220116637) true).map Grid.toRows)
private def box22006_7_gram7_right : Option (Grid 12) := box22006_7_gram7_rightRows.map Grid.ofRows
private theorem box22006_7_gram7_right_eq : splitChild? row22006Orientation.signs box22006_7_gram7_run0 0 0 7 11 (-92379220116637) true = box22006_7_gram7_right := by decide +kernel

private def box22006_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram7_left.bind (run row22006Orientation.signs 26 0x842121508240842084a78042504254818241742084a75476427674204276709474ba84b674b6b460b086b083b38773b8a8b7b397))).map Grid.toRows)
private def box22006_7_gram8_run0 : Option (Grid 12) := box22006_7_gram8_run0Rows.map Grid.ofRows
private theorem box22006_7_gram8_run0_eq : (box22006_7_gram7_left.bind (run row22006Orientation.signs 26 0x842121508240842084a78042504254818241742084a75476427674204276709474ba84b674b6b460b086b083b38773b8a8b7b397)) = box22006_7_gram8_run0 := by decide +kernel

private theorem box22006_7_gram8_run : box22006_7_gram7_left.bind (run row22006Orientation.signs 26 0x842121508240842084a78042504254818241742084a75476427674204276709474ba84b674b6b460b086b083b38773b8a8b7b397) = box22006_7_gram8_run0 :=
  box22006_7_gram8_run0_eq

def box22006_7_gram8 : Tree 12 := .close 26 0x842121508240842084a78042504254818241742084a75476427674204276709474ba84b674b6b460b086b083b38773b8a8b7b397
private theorem box22006_7_gram8_checked : box22006_7_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram8_run (by decide +kernel)

private def box22006_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram7_right.bind (run row22006Orientation.signs 32 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a06480646072704284607420712084a7a097427680647064742084a742767064742074ba7064b4607420b086706474ba86a7b4607420a6b770b6b086b062a6b8a3b8a8b782b7b276))).map Grid.toRows)
private def box22006_7_gram9_run0 : Option (Grid 12) := box22006_7_gram9_run0Rows.map Grid.ofRows
private theorem box22006_7_gram9_run0_eq : (box22006_7_gram7_right.bind (run row22006Orientation.signs 32 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a06480646072704284607420712084a7a097427680647064742084a742767064742074ba7064b4607420b086706474ba86a7b4607420a6b770b6b086b062a6b8a3b8a8b782b7b276)) = box22006_7_gram9_run0 := by decide +kernel

private def box22006_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram9_run0.bind (run row22006Orientation.signs 32 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a064806460727042))).map Grid.toRows)
private def box22006_7_gram9_run32 : Option (Grid 12) := box22006_7_gram9_run32Rows.map Grid.ofRows
private theorem box22006_7_gram9_run32_eq : (box22006_7_gram9_run0.bind (run row22006Orientation.signs 32 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a064806460727042)) = box22006_7_gram9_run32 := by decide +kernel

private def box22006_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram9_run32.bind (run row22006Orientation.signs 11 0xa382a34282a1a2818271432121307120321071bab186))).map Grid.toRows)
private def box22006_7_gram9_run64 : Option (Grid 12) := box22006_7_gram9_run64Rows.map Grid.ofRows
private theorem box22006_7_gram9_run64_eq : (box22006_7_gram9_run32.bind (run row22006Orientation.signs 11 0xa382a34282a1a2818271432121307120321071bab186)) = box22006_7_gram9_run64 := by decide +kernel

private theorem box22006_7_gram9_run : box22006_7_gram7_right.bind (run row22006Orientation.signs 75 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a06480646072704284607420712084a7a097427680647064742084a742767064742074ba7064b4607420b086706474ba86a7b4607420a6b770b6b086b062a6b8a3b8a8b782b7b276) = box22006_7_gram9_run64 :=
  run_from_eq row22006Orientation.signs 32 43 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a06480646072704284607420712084a7a097427680647064742084a742767064742074ba7064b4607420b086706474ba86a7b4607420a6b770b6b086b062a6b8a3b8a8b782b7b276 box22006_7_gram9_run0_eq (run_from_eq row22006Orientation.signs 32 11 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a064806460727042 box22006_7_gram9_run32_eq (box22006_7_gram9_run64_eq))

def box22006_7_gram9 : Tree 12 := .close 75 0xa382a34282a1a2818271432121307120321071bab1864276b17571a461842184a182a1424381842182402130321084ba74bab4a7b186427621848421a190b46082407420b0a984a7a087b0864276a06480646072704284607420712084a7a097427680647064742084a742767064742074ba7064b4607420b086706474ba86a7b4607420a6b770b6b086b062a6b8a3b8a8b782b7b276
private theorem box22006_7_gram9_checked : box22006_7_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram9_run (by decide +kernel)

def box22006_7_gram7 : Tree 12 := .split 1 0xb096 7 11 (-92379220116637) box22006_7_gram8 box22006_7_gram9
private theorem box22006_7_gram7_checked : box22006_7_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box22006_7_gram7_run box22006_7_gram7_left_eq box22006_7_gram7_right_eq box22006_7_gram8_checked box22006_7_gram9_checked

private def box22006_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram6_right.bind (run row22006Orientation.signs 3 0x706484b674b6))).map Grid.toRows)
private def box22006_7_gram10_run0 : Option (Grid 12) := box22006_7_gram10_run0Rows.map Grid.ofRows
private theorem box22006_7_gram10_run0_eq : (box22006_7_gram6_right.bind (run row22006Orientation.signs 3 0x706484b674b6)) = box22006_7_gram10_run0 := by decide +kernel

private theorem box22006_7_gram10_run : box22006_7_gram6_right.bind (run row22006Orientation.signs 3 0x706484b674b6) = box22006_7_gram10_run0 :=
  box22006_7_gram10_run0_eq

private def box22006_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram10_run0 0 0 7 11 (-92379220116637) false).map Grid.toRows)
private def box22006_7_gram10_left : Option (Grid 12) := box22006_7_gram10_leftRows.map Grid.ofRows
private theorem box22006_7_gram10_left_eq : splitChild? row22006Orientation.signs box22006_7_gram10_run0 0 0 7 11 (-92379220116637) false = box22006_7_gram10_left := by decide +kernel

private def box22006_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram10_run0 0 0 7 11 (-92379220116637) true).map Grid.toRows)
private def box22006_7_gram10_right : Option (Grid 12) := box22006_7_gram10_rightRows.map Grid.ofRows
private theorem box22006_7_gram10_right_eq : splitChild? row22006Orientation.signs box22006_7_gram10_run0 0 0 7 11 (-92379220116637) true = box22006_7_gram10_right := by decide +kernel

private def box22006_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram10_left.bind (run row22006Orientation.signs 16 0x9240b0836184806484a761856372b04273b8a8b765b7b4a7b397b09774b6b276))).map Grid.toRows)
private def box22006_7_gram11_run0 : Option (Grid 12) := box22006_7_gram11_run0Rows.map Grid.ofRows
private theorem box22006_7_gram11_run0_eq : (box22006_7_gram10_left.bind (run row22006Orientation.signs 16 0x9240b0836184806484a761856372b04273b8a8b765b7b4a7b397b09774b6b276)) = box22006_7_gram11_run0 := by decide +kernel

private theorem box22006_7_gram11_run : box22006_7_gram10_left.bind (run row22006Orientation.signs 16 0x9240b0836184806484a761856372b04273b8a8b765b7b4a7b397b09774b6b276) = box22006_7_gram11_run0 :=
  box22006_7_gram11_run0_eq

private def box22006_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram11_run0 0 0 6 11 (79815596467998) false).map Grid.toRows)
private def box22006_7_gram11_left : Option (Grid 12) := box22006_7_gram11_leftRows.map Grid.ofRows
private theorem box22006_7_gram11_left_eq : splitChild? row22006Orientation.signs box22006_7_gram11_run0 0 0 6 11 (79815596467998) false = box22006_7_gram11_left := by decide +kernel

private def box22006_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram11_run0 0 0 6 11 (79815596467998) true).map Grid.toRows)
private def box22006_7_gram11_right : Option (Grid 12) := box22006_7_gram11_rightRows.map Grid.ofRows
private theorem box22006_7_gram11_right_eq : splitChild? row22006Orientation.signs box22006_7_gram11_run0 0 0 6 11 (79815596467998) true = box22006_7_gram11_right := by decide +kernel

private def box22006_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram11_left.bind (run row22006Orientation.signs 10 0x8241824084a7427674bab460846086b7b096b086))).map Grid.toRows)
private def box22006_7_gram12_run0 : Option (Grid 12) := box22006_7_gram12_run0Rows.map Grid.ofRows
private theorem box22006_7_gram12_run0_eq : (box22006_7_gram11_left.bind (run row22006Orientation.signs 10 0x8241824084a7427674bab460846086b7b096b086)) = box22006_7_gram12_run0 := by decide +kernel

private theorem box22006_7_gram12_run : box22006_7_gram11_left.bind (run row22006Orientation.signs 10 0x8241824084a7427674bab460846086b7b096b086) = box22006_7_gram12_run0 :=
  box22006_7_gram12_run0_eq

def box22006_7_gram12 : Tree 12 := .close 10 0x8241824084a7427674bab460846086b7b096b086
private theorem box22006_7_gram12_checked : box22006_7_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram12_run (by decide +kernel)

private def box22006_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram11_right.bind (run row22006Orientation.signs 23 0x10939163914394a243a2a392907270626352a342658143616031613063b9a3b865b792b670b6b296b096b386b276))).map Grid.toRows)
private def box22006_7_gram13_run0 : Option (Grid 12) := box22006_7_gram13_run0Rows.map Grid.ofRows
private theorem box22006_7_gram13_run0_eq : (box22006_7_gram11_right.bind (run row22006Orientation.signs 23 0x10939163914394a243a2a392907270626352a342658143616031613063b9a3b865b792b670b6b296b096b386b276)) = box22006_7_gram13_run0 := by decide +kernel

private theorem box22006_7_gram13_run : box22006_7_gram11_right.bind (run row22006Orientation.signs 23 0x10939163914394a243a2a392907270626352a342658143616031613063b9a3b865b792b670b6b296b096b386b276) = box22006_7_gram13_run0 :=
  box22006_7_gram13_run0_eq

def box22006_7_gram13 : Tree 12 := .close 23 0x10939163914394a243a2a392907270626352a342658143616031613063b9a3b865b792b670b6b296b096b386b276
private theorem box22006_7_gram13_checked : box22006_7_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram13_run (by decide +kernel)

def box22006_7_gram11 : Tree 12 := .split 16 0x9240b0836184806484a761856372b04273b8a8b765b7b4a7b397b09774b6b276 6 11 (79815596467998) box22006_7_gram12 box22006_7_gram13
private theorem box22006_7_gram11_checked : box22006_7_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box22006_7_gram11_run box22006_7_gram11_left_eq box22006_7_gram11_right_eq box22006_7_gram12_checked box22006_7_gram13_checked

private def box22006_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram10_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_7_gram14_run0 : Option (Grid 12) := box22006_7_gram14_run0Rows.map Grid.ofRows
private theorem box22006_7_gram14_run0_eq : (box22006_7_gram10_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_7_gram14_run0 := by decide +kernel

private theorem box22006_7_gram14_run : box22006_7_gram10_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_7_gram14_run0 :=
  box22006_7_gram14_run0_eq

private def box22006_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram14_run0 0 0 6 11 (79815596467998) false).map Grid.toRows)
private def box22006_7_gram14_left : Option (Grid 12) := box22006_7_gram14_leftRows.map Grid.ofRows
private theorem box22006_7_gram14_left_eq : splitChild? row22006Orientation.signs box22006_7_gram14_run0 0 0 6 11 (79815596467998) false = box22006_7_gram14_left := by decide +kernel

private def box22006_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram14_run0 0 0 6 11 (79815596467998) true).map Grid.toRows)
private def box22006_7_gram14_right : Option (Grid 12) := box22006_7_gram14_rightRows.map Grid.ofRows
private theorem box22006_7_gram14_right_eq : splitChild? row22006Orientation.signs box22006_7_gram14_run0 0 0 6 11 (79815596467998) true = box22006_7_gram14_right := by decide +kernel

private def box22006_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram14_left.bind (run row22006Orientation.signs 19 0x427674ba74b6b460b0969083806484a774b674bab46098b6b096b052a6b886b798a797b6b276))).map Grid.toRows)
private def box22006_7_gram15_run0 : Option (Grid 12) := box22006_7_gram15_run0Rows.map Grid.ofRows
private theorem box22006_7_gram15_run0_eq : (box22006_7_gram14_left.bind (run row22006Orientation.signs 19 0x427674ba74b6b460b0969083806484a774b674bab46098b6b096b052a6b886b798a797b6b276)) = box22006_7_gram15_run0 := by decide +kernel

private theorem box22006_7_gram15_run : box22006_7_gram14_left.bind (run row22006Orientation.signs 19 0x427674ba74b6b460b0969083806484a774b674bab46098b6b096b052a6b886b798a797b6b276) = box22006_7_gram15_run0 :=
  box22006_7_gram15_run0_eq

private def box22006_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram15_run0 0 0 7 11 (-80868917907517) false).map Grid.toRows)
private def box22006_7_gram15_left : Option (Grid 12) := box22006_7_gram15_leftRows.map Grid.ofRows
private theorem box22006_7_gram15_left_eq : splitChild? row22006Orientation.signs box22006_7_gram15_run0 0 0 7 11 (-80868917907517) false = box22006_7_gram15_left := by decide +kernel

private def box22006_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram15_run0 0 0 7 11 (-80868917907517) true).map Grid.toRows)
private def box22006_7_gram15_right : Option (Grid 12) := box22006_7_gram15_rightRows.map Grid.ofRows
private theorem box22006_7_gram15_right_eq : splitChild? row22006Orientation.signs box22006_7_gram15_run0 0 0 7 11 (-80868917907517) true = box22006_7_gram15_right := by decide +kernel

private def box22006_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram15_left.bind (run row22006Orientation.signs 13 0x82412130321084a742762184846084ba74baa8b782b7b4a774b6))).map Grid.toRows)
private def box22006_7_gram16_run0 : Option (Grid 12) := box22006_7_gram16_run0Rows.map Grid.ofRows
private theorem box22006_7_gram16_run0_eq : (box22006_7_gram15_left.bind (run row22006Orientation.signs 13 0x82412130321084a742762184846084ba74baa8b782b7b4a774b6)) = box22006_7_gram16_run0 := by decide +kernel

private theorem box22006_7_gram16_run : box22006_7_gram15_left.bind (run row22006Orientation.signs 13 0x82412130321084a742762184846084ba74baa8b782b7b4a774b6) = box22006_7_gram16_run0 :=
  box22006_7_gram16_run0_eq

def box22006_7_gram16 : Tree 12 := .close 13 0x82412130321084a742762184846084ba74baa8b782b7b4a774b6
private theorem box22006_7_gram16_checked : box22006_7_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram16_run (by decide +kernel)

private def box22006_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram15_right.bind (run row22006Orientation.signs 26 0x8261824184212130321061a8a1862186618484a2a1422130321086a72186a2766184a16484a261828460a8b7a6b786b782b7b276))).map Grid.toRows)
private def box22006_7_gram17_run0 : Option (Grid 12) := box22006_7_gram17_run0Rows.map Grid.ofRows
private theorem box22006_7_gram17_run0_eq : (box22006_7_gram15_right.bind (run row22006Orientation.signs 26 0x8261824184212130321061a8a1862186618484a2a1422130321086a72186a2766184a16484a261828460a8b7a6b786b782b7b276)) = box22006_7_gram17_run0 := by decide +kernel

private theorem box22006_7_gram17_run : box22006_7_gram15_right.bind (run row22006Orientation.signs 26 0x8261824184212130321061a8a1862186618484a2a1422130321086a72186a2766184a16484a261828460a8b7a6b786b782b7b276) = box22006_7_gram17_run0 :=
  box22006_7_gram17_run0_eq

def box22006_7_gram17 : Tree 12 := .close 26 0x8261824184212130321061a8a1862186618484a2a1422130321086a72186a2766184a16484a261828460a8b7a6b786b782b7b276
private theorem box22006_7_gram17_checked : box22006_7_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram17_run (by decide +kernel)

def box22006_7_gram15 : Tree 12 := .split 19 0x427674ba74b6b460b0969083806484a774b674bab46098b6b096b052a6b886b798a797b6b276 7 11 (-80868917907517) box22006_7_gram16 box22006_7_gram17
private theorem box22006_7_gram15_checked : box22006_7_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box22006_7_gram15_run box22006_7_gram15_left_eq box22006_7_gram15_right_eq box22006_7_gram16_checked box22006_7_gram17_checked

private def box22006_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram14_right.bind (run row22006Orientation.signs 12 0x924042968064706494a298a784a7b09784b674b692b6b276))).map Grid.toRows)
private def box22006_7_gram18_run0 : Option (Grid 12) := box22006_7_gram18_run0Rows.map Grid.ofRows
private theorem box22006_7_gram18_run0_eq : (box22006_7_gram14_right.bind (run row22006Orientation.signs 12 0x924042968064706494a298a784a7b09784b674b692b6b276)) = box22006_7_gram18_run0 := by decide +kernel

private theorem box22006_7_gram18_run : box22006_7_gram14_right.bind (run row22006Orientation.signs 12 0x924042968064706494a298a784a7b09784b674b692b6b276) = box22006_7_gram18_run0 :=
  box22006_7_gram18_run0_eq

private def box22006_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram18_run0 0 0 7 11 (-80868917907517) false).map Grid.toRows)
private def box22006_7_gram18_left : Option (Grid 12) := box22006_7_gram18_leftRows.map Grid.ofRows
private theorem box22006_7_gram18_left_eq : splitChild? row22006Orientation.signs box22006_7_gram18_run0 0 0 7 11 (-80868917907517) false = box22006_7_gram18_left := by decide +kernel

private def box22006_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram18_run0 0 0 7 11 (-80868917907517) true).map Grid.toRows)
private def box22006_7_gram18_right : Option (Grid 12) := box22006_7_gram18_rightRows.map Grid.ofRows
private theorem box22006_7_gram18_right_eq : splitChild? row22006Orientation.signs box22006_7_gram18_run0 0 0 7 11 (-80868917907517) true = box22006_7_gram18_right := by decide +kernel

private def box22006_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram18_left.bind (run row22006Orientation.signs 27 0x9420427694a29072706242909460924074ba60b9a29770b6b4964296b096908394a2b052b042a9b798b7b4a7a29797b674b692b6b276))).map Grid.toRows)
private def box22006_7_gram19_run0 : Option (Grid 12) := box22006_7_gram19_run0Rows.map Grid.ofRows
private theorem box22006_7_gram19_run0_eq : (box22006_7_gram18_left.bind (run row22006Orientation.signs 27 0x9420427694a29072706242909460924074ba60b9a29770b6b4964296b096908394a2b052b042a9b798b7b4a7a29797b674b692b6b276)) = box22006_7_gram19_run0 := by decide +kernel

private theorem box22006_7_gram19_run : box22006_7_gram18_left.bind (run row22006Orientation.signs 27 0x9420427694a29072706242909460924074ba60b9a29770b6b4964296b096908394a2b052b042a9b798b7b4a7a29797b674b692b6b276) = box22006_7_gram19_run0 :=
  box22006_7_gram19_run0_eq

def box22006_7_gram19 : Tree 12 := .close 27 0x9420427694a29072706242909460924074ba60b9a29770b6b4964296b096908394a2b052b042a9b798b7b4a7a29797b674b692b6b276
private theorem box22006_7_gram19_checked : box22006_7_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram19_run (by decide +kernel)

private def box22006_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram18_right.bind (run row22006Orientation.signs 24 0x824184212130321084a7218642766184846084ba74bab4a774b682a6b460b0969083b05298b7a6b786b782b797b6b276))).map Grid.toRows)
private def box22006_7_gram20_run0 : Option (Grid 12) := box22006_7_gram20_run0Rows.map Grid.ofRows
private theorem box22006_7_gram20_run0_eq : (box22006_7_gram18_right.bind (run row22006Orientation.signs 24 0x824184212130321084a7218642766184846084ba74bab4a774b682a6b460b0969083b05298b7a6b786b782b797b6b276)) = box22006_7_gram20_run0 := by decide +kernel

private theorem box22006_7_gram20_run : box22006_7_gram18_right.bind (run row22006Orientation.signs 24 0x824184212130321084a7218642766184846084ba74bab4a774b682a6b460b0969083b05298b7a6b786b782b797b6b276) = box22006_7_gram20_run0 :=
  box22006_7_gram20_run0_eq

def box22006_7_gram20 : Tree 12 := .close 24 0x824184212130321084a7218642766184846084ba74bab4a774b682a6b460b0969083b05298b7a6b786b782b797b6b276
private theorem box22006_7_gram20_checked : box22006_7_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram20_run (by decide +kernel)

def box22006_7_gram18 : Tree 12 := .split 12 0x924042968064706494a298a784a7b09784b674b692b6b276 7 11 (-80868917907517) box22006_7_gram19 box22006_7_gram20
private theorem box22006_7_gram18_checked : box22006_7_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box22006_7_gram18_run box22006_7_gram18_left_eq box22006_7_gram18_right_eq box22006_7_gram19_checked box22006_7_gram20_checked

def box22006_7_gram14 : Tree 12 := .split 1 0xa8b7 6 11 (79815596467998) box22006_7_gram15 box22006_7_gram18
private theorem box22006_7_gram14_checked : box22006_7_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box22006_7_gram14_run box22006_7_gram14_left_eq box22006_7_gram14_right_eq box22006_7_gram15_checked box22006_7_gram18_checked

def box22006_7_gram10 : Tree 12 := .split 3 0x706484b674b6 7 11 (-92379220116637) box22006_7_gram11 box22006_7_gram14
private theorem box22006_7_gram10_checked : box22006_7_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box22006_7_gram10_run box22006_7_gram10_left_eq box22006_7_gram10_right_eq box22006_7_gram11_checked box22006_7_gram14_checked

def box22006_7_gram6 : Tree 12 := .split 0 0x0 6 11 (60982866599303) box22006_7_gram7 box22006_7_gram10
private theorem box22006_7_gram6_checked : box22006_7_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_7_gram6_run box22006_7_gram6_left_eq box22006_7_gram6_right_eq box22006_7_gram7_checked box22006_7_gram10_checked

private def box22006_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram5_right.bind (run row22006Orientation.signs 15 0xb7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7))).map Grid.toRows)
private def box22006_7_gram21_run0 : Option (Grid 12) := box22006_7_gram21_run0Rows.map Grid.ofRows
private theorem box22006_7_gram21_run0_eq : (box22006_7_gram5_right.bind (run row22006Orientation.signs 15 0xb7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7)) = box22006_7_gram21_run0 := by decide +kernel

private theorem box22006_7_gram21_run : box22006_7_gram5_right.bind (run row22006Orientation.signs 15 0xb7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7) = box22006_7_gram21_run0 :=
  box22006_7_gram21_run0_eq

private def box22006_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram21_run0 0 0 6 11 (60982866599303) false).map Grid.toRows)
private def box22006_7_gram21_left : Option (Grid 12) := box22006_7_gram21_leftRows.map Grid.ofRows
private theorem box22006_7_gram21_left_eq : splitChild? row22006Orientation.signs box22006_7_gram21_run0 0 0 6 11 (60982866599303) false = box22006_7_gram21_left := by decide +kernel

private def box22006_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram21_run0 0 0 6 11 (60982866599303) true).map Grid.toRows)
private def box22006_7_gram21_right : Option (Grid 12) := box22006_7_gram21_rightRows.map Grid.ofRows
private theorem box22006_7_gram21_right_eq : splitChild? row22006Orientation.signs box22006_7_gram21_run0 0 0 6 11 (60982866599303) true = box22006_7_gram21_right := by decide +kernel

private def box22006_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram21_left.bind (run row22006Orientation.signs 23 0xa14343a2a382a342a142a3418241432121303210428621866184a16484a2a18261828460a6b886b782b7b27684a2))).map Grid.toRows)
private def box22006_7_gram22_run0 : Option (Grid 12) := box22006_7_gram22_run0Rows.map Grid.ofRows
private theorem box22006_7_gram22_run0_eq : (box22006_7_gram21_left.bind (run row22006Orientation.signs 23 0xa14343a2a382a342a142a3418241432121303210428621866184a16484a2a18261828460a6b886b782b7b27684a2)) = box22006_7_gram22_run0 := by decide +kernel

private theorem box22006_7_gram22_run : box22006_7_gram21_left.bind (run row22006Orientation.signs 23 0xa14343a2a382a342a142a3418241432121303210428621866184a16484a2a18261828460a6b886b782b7b27684a2) = box22006_7_gram22_run0 :=
  box22006_7_gram22_run0_eq

def box22006_7_gram22 : Tree 12 := .close 23 0xa14343a2a382a342a142a3418241432121303210428621866184a16484a2a18261828460a6b886b782b7b27684a2
private theorem box22006_7_gram22_checked : box22006_7_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram22_run (by decide +kernel)

private def box22006_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram21_right.bind (run row22006Orientation.signs 32 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b674a682a62186a276b37561849460846021303210b7a8a8b7a6b786b782a6218673856184908384a28051a6b8b7a8a8b798b7a6b786b785b782b797b6b2766185))).map Grid.toRows)
private def box22006_7_gram23_run0 : Option (Grid 12) := box22006_7_gram23_run0Rows.map Grid.ofRows
private theorem box22006_7_gram23_run0_eq : (box22006_7_gram21_right.bind (run row22006Orientation.signs 32 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b674a682a62186a276b37561849460846021303210b7a8a8b7a6b786b782a6218673856184908384a28051a6b8b7a8a8b798b7a6b786b785b782b797b6b2766185)) = box22006_7_gram23_run0 := by decide +kernel

private def box22006_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram23_run0.bind (run row22006Orientation.signs 28 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b6))).map Grid.toRows)
private def box22006_7_gram23_run32 : Option (Grid 12) := box22006_7_gram23_run32Rows.map Grid.ofRows
private theorem box22006_7_gram23_run32_eq : (box22006_7_gram23_run0.bind (run row22006Orientation.signs 28 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b6)) = box22006_7_gram23_run32 := by decide +kernel

private theorem box22006_7_gram23_run : box22006_7_gram21_right.bind (run row22006Orientation.signs 60 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b674a682a62186a276b37561849460846021303210b7a8a8b7a6b786b782a6218673856184908384a28051a6b8b7a8a8b798b7a6b786b785b782b797b6b2766185) = box22006_7_gram23_run32 :=
  run_from_eq row22006Orientation.signs 32 28 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b674a682a62186a276b37561849460846021303210b7a8a8b7a6b786b782a6218673856184908384a28051a6b8b7a8a8b798b7a6b786b785b782b797b6b2766185 box22006_7_gram23_run0_eq (box22006_7_gram23_run32_eq)

def box22006_7_gram23 : Tree 12 := .close 60 0xa382a3428241423184214321213032102186a2764276618484a243a2618284602130321074a9a3b8b398a9b7a8b798b7a6b782b786a797b674a682a62186a276b37561849460846021303210b7a8a8b7a6b786b782a6218673856184908384a28051a6b8b7a8a8b798b7a6b786b785b782b797b6b2766185
private theorem box22006_7_gram23_checked : box22006_7_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram23_run (by decide +kernel)

def box22006_7_gram21 : Tree 12 := .split 15 0xb7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b7b7a8a8b798a7b7a8a8b7 6 11 (60982866599303) box22006_7_gram22 box22006_7_gram23
private theorem box22006_7_gram21_checked : box22006_7_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box22006_7_gram21_run box22006_7_gram21_left_eq box22006_7_gram21_right_eq box22006_7_gram22_checked box22006_7_gram23_checked

def box22006_7_gram5 : Tree 12 := .split 0 0x0 7 11 (-69358615698396) box22006_7_gram6 box22006_7_gram21
private theorem box22006_7_gram5_checked : box22006_7_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_7_gram5_run box22006_7_gram5_left_eq box22006_7_gram5_right_eq box22006_7_gram6_checked box22006_7_gram21_checked

private def box22006_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram4_right.bind (run row22006Orientation.signs 7 0x653265318460613063b984b6b386))).map Grid.toRows)
private def box22006_7_gram24_run0 : Option (Grid 12) := box22006_7_gram24_run0Rows.map Grid.ofRows
private theorem box22006_7_gram24_run0_eq : (box22006_7_gram4_right.bind (run row22006Orientation.signs 7 0x653265318460613063b984b6b386)) = box22006_7_gram24_run0 := by decide +kernel

private theorem box22006_7_gram24_run : box22006_7_gram4_right.bind (run row22006Orientation.signs 7 0x653265318460613063b984b6b386) = box22006_7_gram24_run0 :=
  box22006_7_gram24_run0_eq

private def box22006_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram24_run0 0 0 7 11 (-69358615698396) false).map Grid.toRows)
private def box22006_7_gram24_left : Option (Grid 12) := box22006_7_gram24_leftRows.map Grid.ofRows
private theorem box22006_7_gram24_left_eq : splitChild? row22006Orientation.signs box22006_7_gram24_run0 0 0 7 11 (-69358615698396) false = box22006_7_gram24_left := by decide +kernel

private def box22006_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_7_gram24_run0 0 0 7 11 (-69358615698396) true).map Grid.toRows)
private def box22006_7_gram24_right : Option (Grid 12) := box22006_7_gram24_rightRows.map Grid.ofRows
private theorem box22006_7_gram24_right_eq : splitChild? row22006Orientation.signs box22006_7_gram24_run0 0 0 7 11 (-69358615698396) true = box22006_7_gram24_right := by decide +kernel

private def box22006_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram24_left.bind (run row22006Orientation.signs 9 0x316063b9b38661846153635265b784a774b6))).map Grid.toRows)
private def box22006_7_gram25_run0 : Option (Grid 12) := box22006_7_gram25_run0Rows.map Grid.ofRows
private theorem box22006_7_gram25_run0_eq : (box22006_7_gram24_left.bind (run row22006Orientation.signs 9 0x316063b9b38661846153635265b784a774b6)) = box22006_7_gram25_run0 := by decide +kernel

private theorem box22006_7_gram25_run : box22006_7_gram24_left.bind (run row22006Orientation.signs 9 0x316063b9b38661846153635265b784a774b6) = box22006_7_gram25_run0 :=
  box22006_7_gram25_run0_eq

def box22006_7_gram25 : Tree 12 := .close 9 0x316063b9b38661846153635265b784a774b6
private theorem box22006_7_gram25_checked : box22006_7_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box22006_7_gram25_run (by decide +kernel)

private def box22006_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_7_gram24_right.bind (run row22006Orientation.signs 23 0xa34243616341613063b9a3b8a8b7b396b386b6756184615363a243a2a3b8b7a8a8b7a6b784a774b6b675b7a8a8b7))).map Grid.toRows)
private def box22006_7_gram26_run0 : Option (Grid 12) := box22006_7_gram26_run0Rows.map Grid.ofRows
private theorem box22006_7_gram26_run0_eq : (box22006_7_gram24_right.bind (run row22006Orientation.signs 23 0xa34243616341613063b9a3b8a8b7b396b386b6756184615363a243a2a3b8b7a8a8b7a6b784a774b6b675b7a8a8b7)) = box22006_7_gram26_run0 := by decide +kernel

private theorem box22006_7_gram26_run : box22006_7_gram24_right.bind (run row22006Orientation.signs 23 0xa34243616341613063b9a3b8a8b7b396b386b6756184615363a243a2a3b8b7a8a8b7a6b784a774b6b675b7a8a8b7) = box22006_7_gram26_run0 :=
  box22006_7_gram26_run0_eq

def box22006_7_gram26 : Tree 12 := .close 23 0xa34243616341613063b9a3b8a8b7b396b386b6756184615363a243a2a3b8b7a8a8b7a6b784a774b6b675b7a8a8b7
private theorem box22006_7_gram26_checked : box22006_7_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box22006_7_gram26_run (by decide +kernel)

def box22006_7_gram24 : Tree 12 := .split 7 0x653265318460613063b984b6b386 7 11 (-69358615698396) box22006_7_gram25 box22006_7_gram26
private theorem box22006_7_gram24_checked : box22006_7_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_7_gram24_run box22006_7_gram24_left_eq box22006_7_gram24_right_eq box22006_7_gram25_checked box22006_7_gram26_checked

def box22006_7_gram4 : Tree 12 := .split 20 0x6372321082532153213032102153502121303210215321303210215321303210a8b7215321303210 6 11 (98648326336693) box22006_7_gram5 box22006_7_gram24
private theorem box22006_7_gram4_checked : box22006_7_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_7_gram4_run box22006_7_gram4_left_eq box22006_7_gram4_right_eq box22006_7_gram5_checked box22006_7_gram24_checked

def box22006_7_gram0 : Tree 12 := .split 13 0x2153805150212130321021532130321073852153b68194602130 7 11 (-115399824534878) box22006_7_gram1 box22006_7_gram4
private theorem box22006_7_gram0_checked : box22006_7_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_7_start = true :=
  Tree.checkToFrom_split_eq box22006_7_gram0_run box22006_7_gram0_left_eq box22006_7_gram0_right_eq box22006_7_gram1_checked box22006_7_gram4_checked

def box22006_7 : CoherenceTree 12 := .box box22006_7_gram0

theorem box22006_7_checked : box22006_7.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22006_7_gram0)
    box22006_7_start_eq box22006_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
