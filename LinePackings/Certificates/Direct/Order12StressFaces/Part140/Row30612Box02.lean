module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30612_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30612_2_start : Option (Grid 12) := box30612_2_startRows.map Grid.ofRows
private theorem box30612_2_start_eq : (some (angleStart row30612Pattern row30612Cuts (207112806300908, 207482242207841))) = box30612_2_start := by decide +kernel

private def box30612_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_start.bind (run row30612Orientation.signs 14 0x42a7b69576a295b7a2b7a897a297316474a39463406395b240613160))).map Grid.toRows)
private def box30612_2_gram0_run0 : Option (Grid 12) := box30612_2_gram0_run0Rows.map Grid.ofRows
private theorem box30612_2_gram0_run0_eq : (box30612_2_start.bind (run row30612Orientation.signs 14 0x42a7b69576a295b7a2b7a897a297316474a39463406395b240613160)) = box30612_2_gram0_run0 := by decide +kernel

private theorem box30612_2_gram0_run : box30612_2_start.bind (run row30612Orientation.signs 14 0x42a7b69576a295b7a2b7a897a297316474a39463406395b240613160) = box30612_2_gram0_run0 :=
  box30612_2_gram0_run0_eq

private def box30612_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram0_run0 0 0 8 10 (-114872357371954) false).map Grid.toRows)
private def box30612_2_gram0_left : Option (Grid 12) := box30612_2_gram0_leftRows.map Grid.ofRows
private theorem box30612_2_gram0_left_eq : splitChild? row30612Orientation.signs box30612_2_gram0_run0 0 0 8 10 (-114872357371954) false = box30612_2_gram0_left := by decide +kernel

private def box30612_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram0_run0 0 0 8 10 (-114872357371954) true).map Grid.toRows)
private def box30612_2_gram0_right : Option (Grid 12) := box30612_2_gram0_rightRows.map Grid.ofRows
private theorem box30612_2_gram0_right_eq : splitChild? row30612Orientation.signs box30612_2_gram0_run0 0 0 8 10 (-114872357371954) true = box30612_2_gram0_right := by decide +kernel

private def box30612_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram0_left.bind (run row30612Orientation.signs 23 0xa8646482a8428642a832863286313240423032b982a742a792a681a4a28486a3a1637492423032b9b3a882a7a384))).map Grid.toRows)
private def box30612_2_gram1_run0 : Option (Grid 12) := box30612_2_gram1_run0Rows.map Grid.ofRows
private theorem box30612_2_gram1_run0_eq : (box30612_2_gram0_left.bind (run row30612Orientation.signs 23 0xa8646482a8428642a832863286313240423032b982a742a792a681a4a28486a3a1637492423032b9b3a882a7a384)) = box30612_2_gram1_run0 := by decide +kernel

private theorem box30612_2_gram1_run : box30612_2_gram0_left.bind (run row30612Orientation.signs 23 0xa8646482a8428642a832863286313240423032b982a742a792a681a4a28486a3a1637492423032b9b3a882a7a384) = box30612_2_gram1_run0 :=
  box30612_2_gram1_run0_eq

def box30612_2_gram1 : Tree 12 := .close 23 0xa8646482a8428642a832863286313240423032b982a742a792a681a4a28486a3a1637492423032b9b3a882a7a384
private theorem box30612_2_gram1_checked : box30612_2_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box30612_2_gram1_run (by decide +kernel)

private def box30612_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram0_right.bind (run row30612Orientation.signs 2 0x42a774a8))).map Grid.toRows)
private def box30612_2_gram2_run0 : Option (Grid 12) := box30612_2_gram2_run0Rows.map Grid.ofRows
private theorem box30612_2_gram2_run0_eq : (box30612_2_gram0_right.bind (run row30612Orientation.signs 2 0x42a774a8)) = box30612_2_gram2_run0 := by decide +kernel

private theorem box30612_2_gram2_run : box30612_2_gram0_right.bind (run row30612Orientation.signs 2 0x42a774a8) = box30612_2_gram2_run0 :=
  box30612_2_gram2_run0_eq

private def box30612_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram2_run0 0 0 8 9 (113417175218204) false).map Grid.toRows)
private def box30612_2_gram2_left : Option (Grid 12) := box30612_2_gram2_leftRows.map Grid.ofRows
private theorem box30612_2_gram2_left_eq : splitChild? row30612Orientation.signs box30612_2_gram2_run0 0 0 8 9 (113417175218204) false = box30612_2_gram2_left := by decide +kernel

private def box30612_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram2_run0 0 0 8 9 (113417175218204) true).map Grid.toRows)
private def box30612_2_gram2_right : Option (Grid 12) := box30612_2_gram2_rightRows.map Grid.ofRows
private theorem box30612_2_gram2_right_eq : splitChild? row30612Orientation.signs box30612_2_gram2_run0 0 0 8 9 (113417175218204) true = box30612_2_gram2_right := by decide +kernel

private def box30612_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram2_left.bind (run row30612Orientation.signs 4 0x423032b9b3988693))).map Grid.toRows)
private def box30612_2_gram3_run0 : Option (Grid 12) := box30612_2_gram3_run0Rows.map Grid.ofRows
private theorem box30612_2_gram3_run0_eq : (box30612_2_gram2_left.bind (run row30612Orientation.signs 4 0x423032b9b3988693)) = box30612_2_gram3_run0 := by decide +kernel

private theorem box30612_2_gram3_run : box30612_2_gram2_left.bind (run row30612Orientation.signs 4 0x423032b9b3988693) = box30612_2_gram3_run0 :=
  box30612_2_gram3_run0_eq

private def box30612_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram3_run0 0 0 8 10 (-69094882116934) false).map Grid.toRows)
private def box30612_2_gram3_left : Option (Grid 12) := box30612_2_gram3_leftRows.map Grid.ofRows
private theorem box30612_2_gram3_left_eq : splitChild? row30612Orientation.signs box30612_2_gram3_run0 0 0 8 10 (-69094882116934) false = box30612_2_gram3_left := by decide +kernel

private def box30612_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram3_run0 0 0 8 10 (-69094882116934) true).map Grid.toRows)
private def box30612_2_gram3_right : Option (Grid 12) := box30612_2_gram3_rightRows.map Grid.ofRows
private theorem box30612_2_gram3_right_eq : splitChild? row30612Orientation.signs box30612_2_gram3_run0 0 0 8 10 (-69094882116934) true = box30612_2_gram3_right := by decide +kernel

private def box30612_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram3_left.bind (run row30612Orientation.signs 5 0x80638297806486a782a7))).map Grid.toRows)
private def box30612_2_gram4_run0 : Option (Grid 12) := box30612_2_gram4_run0Rows.map Grid.ofRows
private theorem box30612_2_gram4_run0_eq : (box30612_2_gram3_left.bind (run row30612Orientation.signs 5 0x80638297806486a782a7)) = box30612_2_gram4_run0 := by decide +kernel

private theorem box30612_2_gram4_run : box30612_2_gram3_left.bind (run row30612Orientation.signs 5 0x80638297806486a782a7) = box30612_2_gram4_run0 :=
  box30612_2_gram4_run0_eq

private def box30612_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram4_run0 0 0 8 9 (68367291040059) false).map Grid.toRows)
private def box30612_2_gram4_left : Option (Grid 12) := box30612_2_gram4_leftRows.map Grid.ofRows
private theorem box30612_2_gram4_left_eq : splitChild? row30612Orientation.signs box30612_2_gram4_run0 0 0 8 9 (68367291040059) false = box30612_2_gram4_left := by decide +kernel

private def box30612_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram4_run0 0 0 8 9 (68367291040059) true).map Grid.toRows)
private def box30612_2_gram4_right : Option (Grid 12) := box30612_2_gram4_rightRows.map Grid.ofRows
private theorem box30612_2_gram4_right_eq : splitChild? row30612Orientation.signs box30612_2_gram4_run0 0 0 8 9 (68367291040059) true = box30612_2_gram4_right := by decide +kernel

private def box30612_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram4_left.bind (run row30612Orientation.signs 19 0x6043438260828032806132808230423032b986a982a992a842a8a2988297a896816480648693))).map Grid.toRows)
private def box30612_2_gram5_run0 : Option (Grid 12) := box30612_2_gram5_run0Rows.map Grid.ofRows
private theorem box30612_2_gram5_run0_eq : (box30612_2_gram4_left.bind (run row30612Orientation.signs 19 0x6043438260828032806132808230423032b986a982a992a842a8a2988297a896816480648693)) = box30612_2_gram5_run0 := by decide +kernel

private theorem box30612_2_gram5_run : box30612_2_gram4_left.bind (run row30612Orientation.signs 19 0x6043438260828032806132808230423032b986a982a992a842a8a2988297a896816480648693) = box30612_2_gram5_run0 :=
  box30612_2_gram5_run0_eq

def box30612_2_gram5 : Tree 12 := .close 19 0x6043438260828032806132808230423032b986a982a992a842a8a2988297a896816480648693
private theorem box30612_2_gram5_checked : box30612_2_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30612_2_gram5_run (by decide +kernel)

private theorem box30612_2_gram6_run : box30612_2_gram4_right.bind (run row30612Orientation.signs 0 0x0) = box30612_2_gram4_right :=
  run_from_zero row30612Orientation.signs 0 box30612_2_gram4_right

private def box30612_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram4_right 0 0 8 10 (-91983619744444) false).map Grid.toRows)
private def box30612_2_gram6_left : Option (Grid 12) := box30612_2_gram6_leftRows.map Grid.ofRows
private theorem box30612_2_gram6_left_eq : splitChild? row30612Orientation.signs box30612_2_gram4_right 0 0 8 10 (-91983619744444) false = box30612_2_gram6_left := by decide +kernel

private def box30612_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram4_right 0 0 8 10 (-91983619744444) true).map Grid.toRows)
private def box30612_2_gram6_right : Option (Grid 12) := box30612_2_gram6_rightRows.map Grid.ofRows
private theorem box30612_2_gram6_right_eq : splitChild? row30612Orientation.signs box30612_2_gram4_right 0 0 8 10 (-91983619744444) true = box30612_2_gram6_right := by decide +kernel

private def box30612_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram6_left.bind (run row30612Orientation.signs 3 0x324042a774a8))).map Grid.toRows)
private def box30612_2_gram7_run0 : Option (Grid 12) := box30612_2_gram7_run0Rows.map Grid.ofRows
private theorem box30612_2_gram7_run0_eq : (box30612_2_gram6_left.bind (run row30612Orientation.signs 3 0x324042a774a8)) = box30612_2_gram7_run0 := by decide +kernel

private theorem box30612_2_gram7_run : box30612_2_gram6_left.bind (run row30612Orientation.signs 3 0x324042a774a8) = box30612_2_gram7_run0 :=
  box30612_2_gram7_run0_eq

private def box30612_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram7_run0 0 0 8 9 (90892233129131) false).map Grid.toRows)
private def box30612_2_gram7_left : Option (Grid 12) := box30612_2_gram7_leftRows.map Grid.ofRows
private theorem box30612_2_gram7_left_eq : splitChild? row30612Orientation.signs box30612_2_gram7_run0 0 0 8 9 (90892233129131) false = box30612_2_gram7_left := by decide +kernel

private def box30612_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram7_run0 0 0 8 9 (90892233129131) true).map Grid.toRows)
private def box30612_2_gram7_right : Option (Grid 12) := box30612_2_gram7_rightRows.map Grid.ofRows
private theorem box30612_2_gram7_right_eq : splitChild? row30612Orientation.signs box30612_2_gram7_run0 0 0 8 9 (90892233129131) true = box30612_2_gram7_right := by decide +kernel

private def box30612_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram7_left.bind (run row30612Orientation.signs 18 0x31a6a396a386a384a18481638642634232404230432082b932b942a7829792a6a2848297))).map Grid.toRows)
private def box30612_2_gram8_run0 : Option (Grid 12) := box30612_2_gram8_run0Rows.map Grid.ofRows
private theorem box30612_2_gram8_run0_eq : (box30612_2_gram7_left.bind (run row30612Orientation.signs 18 0x31a6a396a386a384a18481638642634232404230432082b932b942a7829792a6a2848297)) = box30612_2_gram8_run0 := by decide +kernel

private theorem box30612_2_gram8_run : box30612_2_gram7_left.bind (run row30612Orientation.signs 18 0x31a6a396a386a384a18481638642634232404230432082b932b942a7829792a6a2848297) = box30612_2_gram8_run0 :=
  box30612_2_gram8_run0_eq

def box30612_2_gram8 : Tree 12 := .close 18 0x31a6a396a386a384a18481638642634232404230432082b932b942a7829792a6a2848297
private theorem box30612_2_gram8_checked : box30612_2_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30612_2_gram8_run (by decide +kernel)

private def box30612_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram7_right.bind (run row30612Orientation.signs 14 0x321032b992a62165a28431646143214331604230213063b932b9b398))).map Grid.toRows)
private def box30612_2_gram9_run0 : Option (Grid 12) := box30612_2_gram9_run0Rows.map Grid.ofRows
private theorem box30612_2_gram9_run0_eq : (box30612_2_gram7_right.bind (run row30612Orientation.signs 14 0x321032b992a62165a28431646143214331604230213063b932b9b398)) = box30612_2_gram9_run0 := by decide +kernel

private theorem box30612_2_gram9_run : box30612_2_gram7_right.bind (run row30612Orientation.signs 14 0x321032b992a62165a28431646143214331604230213063b932b9b398) = box30612_2_gram9_run0 :=
  box30612_2_gram9_run0_eq

def box30612_2_gram9 : Tree 12 := .close 14 0x321032b992a62165a28431646143214331604230213063b932b9b398
private theorem box30612_2_gram9_checked : box30612_2_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30612_2_gram9_run (by decide +kernel)

def box30612_2_gram7 : Tree 12 := .split 3 0x324042a774a8 8 9 (90892233129131) box30612_2_gram8 box30612_2_gram9
private theorem box30612_2_gram7_checked : box30612_2_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30612_2_gram7_run box30612_2_gram7_left_eq box30612_2_gram7_right_eq box30612_2_gram8_checked box30612_2_gram9_checked

private def box30612_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram6_right.bind (run row30612Orientation.signs 32 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487a18581a47631816085ba75a885a7a5877385a18571848164816380638653534185ba53b875a886a785a7a5875487214376a2324085ba74a873a885a742a7a287))).map Grid.toRows)
private def box30612_2_gram10_run0 : Option (Grid 12) := box30612_2_gram10_run0Rows.map Grid.ofRows
private theorem box30612_2_gram10_run0_eq : (box30612_2_gram6_right.bind (run row30612Orientation.signs 32 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487a18581a47631816085ba75a885a7a5877385a18571848164816380638653534185ba53b875a886a785a7a5875487214376a2324085ba74a873a885a742a7a287)) = box30612_2_gram10_run0 := by decide +kernel

private def box30612_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram10_run0.bind (run row30612Orientation.signs 32 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487))).map Grid.toRows)
private def box30612_2_gram10_run32 : Option (Grid 12) := box30612_2_gram10_run32Rows.map Grid.ofRows
private theorem box30612_2_gram10_run32_eq : (box30612_2_gram10_run0.bind (run row30612Orientation.signs 32 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487)) = box30612_2_gram10_run32 := by decide +kernel

private def box30612_2_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram10_run32.bind (run row30612Orientation.signs 32 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4))).map Grid.toRows)
private def box30612_2_gram10_run64 : Option (Grid 12) := box30612_2_gram10_run64Rows.map Grid.ofRows
private theorem box30612_2_gram10_run64_eq : (box30612_2_gram10_run32.bind (run row30612Orientation.signs 32 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4)) = box30612_2_gram10_run64 := by decide +kernel

private def box30612_2_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram10_run64.bind (run row30612Orientation.signs 28 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385))).map Grid.toRows)
private def box30612_2_gram10_run96 : Option (Grid 12) := box30612_2_gram10_run96Rows.map Grid.ofRows
private theorem box30612_2_gram10_run96_eq : (box30612_2_gram10_run64.bind (run row30612Orientation.signs 28 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385)) = box30612_2_gram10_run96 := by decide +kernel

private theorem box30612_2_gram10_run : box30612_2_gram6_right.bind (run row30612Orientation.signs 124 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487a18581a47631816085ba75a885a7a5877385a18571848164816380638653534185ba53b875a886a785a7a5875487214376a2324085ba74a873a885a742a7a287) = box30612_2_gram10_run96 :=
  run_from_eq row30612Orientation.signs 32 92 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487a18581a47631816085ba75a885a7a5877385a18571848164816380638653534185ba53b875a886a785a7a5875487214376a2324085ba74a873a885a742a7a287 box30612_2_gram10_run0_eq (run_from_eq row30612Orientation.signs 32 60 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487 box30612_2_gram10_run32_eq (run_from_eq row30612Orientation.signs 32 28 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4 box30612_2_gram10_run64_eq (box30612_2_gram10_run96_eq)))

def box30612_2_gram10 : Tree 12 := .close 124 0x6043605250323281537143618261406150418631816031606130213063a953b831b8b1a885a7829792a6a5964386a286a1864086a395a385b1758175326571a4a18495835463806386537562605253715041763181607385a18571856185817571a4a1845083546386535371806181607385a185817571a4a184816480648653537181607385a185718581a471a4a1848653537181607385a18581a471a4a1848163806386537153534185ba53b875a886a785a7a5875487a18581a47631816085ba75a885a7a5877385a18571848164816380638653534185ba53b875a886a785a7a5875487214376a2324085ba74a873a885a742a7a287
private theorem box30612_2_gram10_checked : box30612_2_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30612_2_gram10_run (by decide +kernel)

def box30612_2_gram6 : Tree 12 := .split 0 0x0 8 10 (-91983619744444) box30612_2_gram7 box30612_2_gram10
private theorem box30612_2_gram6_checked : box30612_2_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_2_gram6_run box30612_2_gram6_left_eq box30612_2_gram6_right_eq box30612_2_gram7_checked box30612_2_gram10_checked

def box30612_2_gram4 : Tree 12 := .split 5 0x80638297806486a782a7 8 9 (68367291040059) box30612_2_gram5 box30612_2_gram6
private theorem box30612_2_gram4_checked : box30612_2_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box30612_2_gram4_run box30612_2_gram4_left_eq box30612_2_gram4_right_eq box30612_2_gram5_checked box30612_2_gram6_checked

private def box30612_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram3_right.bind (run row30612Orientation.signs 12 0x8653534153b986a985a995a854a798a5a87485ba74a886a4))).map Grid.toRows)
private def box30612_2_gram11_run0 : Option (Grid 12) := box30612_2_gram11_run0Rows.map Grid.ofRows
private theorem box30612_2_gram11_run0_eq : (box30612_2_gram3_right.bind (run row30612Orientation.signs 12 0x8653534153b986a985a995a854a798a5a87485ba74a886a4)) = box30612_2_gram11_run0 := by decide +kernel

private theorem box30612_2_gram11_run : box30612_2_gram3_right.bind (run row30612Orientation.signs 12 0x8653534153b986a985a995a854a798a5a87485ba74a886a4) = box30612_2_gram11_run0 :=
  box30612_2_gram11_run0_eq

def box30612_2_gram11 : Tree 12 := .close 12 0x8653534153b986a985a995a854a798a5a87485ba74a886a4
private theorem box30612_2_gram11_checked : box30612_2_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30612_2_gram11_run (by decide +kernel)

def box30612_2_gram3 : Tree 12 := .split 4 0x423032b9b3988693 8 10 (-69094882116934) box30612_2_gram4 box30612_2_gram11
private theorem box30612_2_gram3_checked : box30612_2_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30612_2_gram3_run box30612_2_gram3_left_eq box30612_2_gram3_right_eq box30612_2_gram4_checked box30612_2_gram11_checked

private def box30612_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram2_right.bind (run row30612Orientation.signs 3 0x906494878694))).map Grid.toRows)
private def box30612_2_gram12_run0 : Option (Grid 12) := box30612_2_gram12_run0Rows.map Grid.ofRows
private theorem box30612_2_gram12_run0_eq : (box30612_2_gram2_right.bind (run row30612Orientation.signs 3 0x906494878694)) = box30612_2_gram12_run0 := by decide +kernel

private theorem box30612_2_gram12_run : box30612_2_gram2_right.bind (run row30612Orientation.signs 3 0x906494878694) = box30612_2_gram12_run0 :=
  box30612_2_gram12_run0_eq

private def box30612_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram12_run0 0 0 8 10 (-69094882116934) false).map Grid.toRows)
private def box30612_2_gram12_left : Option (Grid 12) := box30612_2_gram12_leftRows.map Grid.ofRows
private theorem box30612_2_gram12_left_eq : splitChild? row30612Orientation.signs box30612_2_gram12_run0 0 0 8 10 (-69094882116934) false = box30612_2_gram12_left := by decide +kernel

private def box30612_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram12_run0 0 0 8 10 (-69094882116934) true).map Grid.toRows)
private def box30612_2_gram12_right : Option (Grid 12) := box30612_2_gram12_rightRows.map Grid.ofRows
private theorem box30612_2_gram12_right_eq : splitChild? row30612Orientation.signs box30612_2_gram12_run0 0 0 8 10 (-69094882116934) true = box30612_2_gram12_right := by decide +kernel

private def box30612_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram12_left.bind (run row30612Orientation.signs 3 0x8640809382a7))).map Grid.toRows)
private def box30612_2_gram13_run0 : Option (Grid 12) := box30612_2_gram13_run0Rows.map Grid.ofRows
private theorem box30612_2_gram13_run0_eq : (box30612_2_gram12_left.bind (run row30612Orientation.signs 3 0x8640809382a7)) = box30612_2_gram13_run0 := by decide +kernel

private theorem box30612_2_gram13_run : box30612_2_gram12_left.bind (run row30612Orientation.signs 3 0x8640809382a7) = box30612_2_gram13_run0 :=
  box30612_2_gram13_run0_eq

private def box30612_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram13_run0 0 0 8 9 (151802635634398) false).map Grid.toRows)
private def box30612_2_gram13_left : Option (Grid 12) := box30612_2_gram13_leftRows.map Grid.ofRows
private theorem box30612_2_gram13_left_eq : splitChild? row30612Orientation.signs box30612_2_gram13_run0 0 0 8 9 (151802635634398) false = box30612_2_gram13_left := by decide +kernel

private def box30612_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_2_gram13_run0 0 0 8 9 (151802635634398) true).map Grid.toRows)
private def box30612_2_gram13_right : Option (Grid 12) := box30612_2_gram13_rightRows.map Grid.ofRows
private theorem box30612_2_gram13_right_eq : splitChild? row30612Orientation.signs box30612_2_gram13_run0 0 0 8 9 (151802635634398) true = box30612_2_gram13_right := by decide +kernel

private def box30612_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram13_left.bind (run row30612Orientation.signs 32 0x90649083406394a280726052507140617190428082705097a28742879175609471847084816490648093908370b294a2b09270828061816086404230913086b982b932b992a6b6959064b0938093908395a294a28061a28742878164423086b982b932b9b398))).map Grid.toRows)
private def box30612_2_gram14_run0 : Option (Grid 12) := box30612_2_gram14_run0Rows.map Grid.ofRows
private theorem box30612_2_gram14_run0_eq : (box30612_2_gram13_left.bind (run row30612Orientation.signs 32 0x90649083406394a280726052507140617190428082705097a28742879175609471847084816490648093908370b294a2b09270828061816086404230913086b982b932b992a6b6959064b0938093908395a294a28061a28742878164423086b982b932b9b398)) = box30612_2_gram14_run0 := by decide +kernel

private def box30612_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram14_run0.bind (run row30612Orientation.signs 19 0x90649083406394a280726052507140617190428082705097a287428791756094718470848164))).map Grid.toRows)
private def box30612_2_gram14_run32 : Option (Grid 12) := box30612_2_gram14_run32Rows.map Grid.ofRows
private theorem box30612_2_gram14_run32_eq : (box30612_2_gram14_run0.bind (run row30612Orientation.signs 19 0x90649083406394a280726052507140617190428082705097a287428791756094718470848164)) = box30612_2_gram14_run32 := by decide +kernel

private theorem box30612_2_gram14_run : box30612_2_gram13_left.bind (run row30612Orientation.signs 51 0x90649083406394a280726052507140617190428082705097a28742879175609471847084816490648093908370b294a2b09270828061816086404230913086b982b932b992a6b6959064b0938093908395a294a28061a28742878164423086b982b932b9b398) = box30612_2_gram14_run32 :=
  run_from_eq row30612Orientation.signs 32 19 0x90649083406394a280726052507140617190428082705097a28742879175609471847084816490648093908370b294a2b09270828061816086404230913086b982b932b992a6b6959064b0938093908395a294a28061a28742878164423086b982b932b9b398 box30612_2_gram14_run0_eq (box30612_2_gram14_run32_eq)

def box30612_2_gram14 : Tree 12 := .close 51 0x90649083406394a280726052507140617190428082705097a28742879175609471847084816490648093908370b294a2b09270828061816086404230913086b982b932b992a6b6959064b0938093908395a294a28061a28742878164423086b982b932b9b398
private theorem box30612_2_gram14_checked : box30612_2_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box30612_2_gram14_run (by decide +kernel)

private def box30612_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram13_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_2_gram15_run0 : Option (Grid 12) := box30612_2_gram15_run0Rows.map Grid.ofRows
private theorem box30612_2_gram15_run0_eq : (box30612_2_gram13_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_2_gram15_run0 := by decide +kernel

private theorem box30612_2_gram15_run : box30612_2_gram13_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_2_gram15_run0 :=
  box30612_2_gram15_run0_eq

def box30612_2_gram15 : Tree 12 := .close 1 0xa098
private theorem box30612_2_gram15_checked : box30612_2_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box30612_2_gram15_run (by decide +kernel)

def box30612_2_gram13 : Tree 12 := .split 3 0x8640809382a7 8 9 (151802635634398) box30612_2_gram14 box30612_2_gram15
private theorem box30612_2_gram13_checked : box30612_2_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30612_2_gram13_run box30612_2_gram13_left_eq box30612_2_gram13_right_eq box30612_2_gram14_checked box30612_2_gram15_checked

private def box30612_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram12_right.bind (run row30612Orientation.signs 32 0x321032b9b3983197219798b591b5b3a5a385738591857185b175926571a4a394b184a184718481549583816398425341864085ba82ba86b994b853b875a8b4a854a8b3a873a885a7b4a754a74297a8748093984285ba82ba74a842a8))).map Grid.toRows)
private def box30612_2_gram16_run0 : Option (Grid 12) := box30612_2_gram16_run0Rows.map Grid.ofRows
private theorem box30612_2_gram16_run0_eq : (box30612_2_gram12_right.bind (run row30612Orientation.signs 32 0x321032b9b3983197219798b591b5b3a5a385738591857185b175926571a4a394b184a184718481549583816398425341864085ba82ba86b994b853b875a8b4a854a8b3a873a885a7b4a754a74297a8748093984285ba82ba74a842a8)) = box30612_2_gram16_run0 := by decide +kernel

private def box30612_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_2_gram16_run0.bind (run row30612Orientation.signs 14 0x321032b9b3983197219798b591b5b3a5a385738591857185b1759265))).map Grid.toRows)
private def box30612_2_gram16_run32 : Option (Grid 12) := box30612_2_gram16_run32Rows.map Grid.ofRows
private theorem box30612_2_gram16_run32_eq : (box30612_2_gram16_run0.bind (run row30612Orientation.signs 14 0x321032b9b3983197219798b591b5b3a5a385738591857185b1759265)) = box30612_2_gram16_run32 := by decide +kernel

private theorem box30612_2_gram16_run : box30612_2_gram12_right.bind (run row30612Orientation.signs 46 0x321032b9b3983197219798b591b5b3a5a385738591857185b175926571a4a394b184a184718481549583816398425341864085ba82ba86b994b853b875a8b4a854a8b3a873a885a7b4a754a74297a8748093984285ba82ba74a842a8) = box30612_2_gram16_run32 :=
  run_from_eq row30612Orientation.signs 32 14 0x321032b9b3983197219798b591b5b3a5a385738591857185b175926571a4a394b184a184718481549583816398425341864085ba82ba86b994b853b875a8b4a854a8b3a873a885a7b4a754a74297a8748093984285ba82ba74a842a8 box30612_2_gram16_run0_eq (box30612_2_gram16_run32_eq)

def box30612_2_gram16 : Tree 12 := .close 46 0x321032b9b3983197219798b591b5b3a5a385738591857185b175926571a4a394b184a184718481549583816398425341864085ba82ba86b994b853b875a8b4a854a8b3a873a885a7b4a754a74297a8748093984285ba82ba74a842a8
private theorem box30612_2_gram16_checked : box30612_2_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box30612_2_gram16_run (by decide +kernel)

def box30612_2_gram12 : Tree 12 := .split 3 0x906494878694 8 10 (-69094882116934) box30612_2_gram13 box30612_2_gram16
private theorem box30612_2_gram12_checked : box30612_2_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30612_2_gram12_run box30612_2_gram12_left_eq box30612_2_gram12_right_eq box30612_2_gram13_checked box30612_2_gram16_checked

def box30612_2_gram2 : Tree 12 := .split 2 0x42a774a8 8 9 (113417175218204) box30612_2_gram3 box30612_2_gram12
private theorem box30612_2_gram2_checked : box30612_2_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_2_gram2_run box30612_2_gram2_left_eq box30612_2_gram2_right_eq box30612_2_gram3_checked box30612_2_gram12_checked

def box30612_2_gram0 : Tree 12 := .split 14 0x42a7b69576a295b7a2b7a897a297316474a39463406395b240613160 8 10 (-114872357371954) box30612_2_gram1 box30612_2_gram2
private theorem box30612_2_gram0_checked : box30612_2_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_2_start = true :=
  Tree.checkToFrom_split_eq box30612_2_gram0_run box30612_2_gram0_left_eq box30612_2_gram0_right_eq box30612_2_gram1_checked box30612_2_gram2_checked

def box30612_2 : CoherenceTree 12 := .box box30612_2_gram0

theorem box30612_2_checked : box30612_2.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30612_2_gram0)
    box30612_2_start_eq box30612_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
