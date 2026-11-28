module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27477_9_start : Option (Grid 12) := box27477_9_startRows.map Grid.ofRows
private theorem box27477_9_start_eq : (some (angleStart row27477Pattern row27477Cuts (207112806300908, 207482242207841))) = box27477_9_start := by decide +kernel

private def box27477_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_start.bind (run row27477Orientation.signs 9 0x502132102165652160212165652121656521))).map Grid.toRows)
private def box27477_9_gram0_run0 : Option (Grid 12) := box27477_9_gram0_run0Rows.map Grid.ofRows
private theorem box27477_9_gram0_run0_eq : (box27477_9_start.bind (run row27477Orientation.signs 9 0x502132102165652160212165652121656521)) = box27477_9_gram0_run0 := by decide +kernel

private theorem box27477_9_gram0_run : box27477_9_start.bind (run row27477Orientation.signs 9 0x502132102165652160212165652121656521) = box27477_9_gram0_run0 :=
  box27477_9_gram0_run0_eq

private def box27477_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram0_run0 0 0 1 7 (-116623087544410) false).map Grid.toRows)
private def box27477_9_gram0_left : Option (Grid 12) := box27477_9_gram0_leftRows.map Grid.ofRows
private theorem box27477_9_gram0_left_eq : splitChild? row27477Orientation.signs box27477_9_gram0_run0 0 0 1 7 (-116623087544410) false = box27477_9_gram0_left := by decide +kernel

private def box27477_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram0_run0 0 0 1 7 (-116623087544410) true).map Grid.toRows)
private def box27477_9_gram0_right : Option (Grid 12) := box27477_9_gram0_rightRows.map Grid.ofRows
private theorem box27477_9_gram0_right_eq : splitChild? row27477Orientation.signs box27477_9_gram0_run0 0 0 1 7 (-116623087544410) true = box27477_9_gram0_right := by decide +kernel

private def box27477_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram0_left.bind (run row27477Orientation.signs 7 0x9173765363727321327170417621))).map Grid.toRows)
private def box27477_9_gram1_run0 : Option (Grid 12) := box27477_9_gram1_run0Rows.map Grid.ofRows
private theorem box27477_9_gram1_run0_eq : (box27477_9_gram0_left.bind (run row27477Orientation.signs 7 0x9173765363727321327170417621)) = box27477_9_gram1_run0 := by decide +kernel

private theorem box27477_9_gram1_run : box27477_9_gram0_left.bind (run row27477Orientation.signs 7 0x9173765363727321327170417621) = box27477_9_gram1_run0 :=
  box27477_9_gram1_run0_eq

private def box27477_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram1_run0 0 0 0 7 (80278886355272) false).map Grid.toRows)
private def box27477_9_gram1_left : Option (Grid 12) := box27477_9_gram1_leftRows.map Grid.ofRows
private theorem box27477_9_gram1_left_eq : splitChild? row27477Orientation.signs box27477_9_gram1_run0 0 0 0 7 (80278886355272) false = box27477_9_gram1_left := by decide +kernel

private def box27477_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram1_run0 0 0 0 7 (80278886355272) true).map Grid.toRows)
private def box27477_9_gram1_right : Option (Grid 12) := box27477_9_gram1_rightRows.map Grid.ofRows
private theorem box27477_9_gram1_right_eq : splitChild? row27477Orientation.signs box27477_9_gram1_run0 0 0 0 7 (80278886355272) true = box27477_9_gram1_right := by decide +kernel

private def box27477_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram1_left.bind (run row27477Orientation.signs 5 0x60217653637254717130))).map Grid.toRows)
private def box27477_9_gram2_run0 : Option (Grid 12) := box27477_9_gram2_run0Rows.map Grid.ofRows
private theorem box27477_9_gram2_run0_eq : (box27477_9_gram1_left.bind (run row27477Orientation.signs 5 0x60217653637254717130)) = box27477_9_gram2_run0 := by decide +kernel

private theorem box27477_9_gram2_run : box27477_9_gram1_left.bind (run row27477Orientation.signs 5 0x60217653637254717130) = box27477_9_gram2_run0 :=
  box27477_9_gram2_run0_eq

private def box27477_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram2_run0 0 0 0 7 (51798146608593) false).map Grid.toRows)
private def box27477_9_gram2_left : Option (Grid 12) := box27477_9_gram2_leftRows.map Grid.ofRows
private theorem box27477_9_gram2_left_eq : splitChild? row27477Orientation.signs box27477_9_gram2_run0 0 0 0 7 (51798146608593) false = box27477_9_gram2_left := by decide +kernel

private def box27477_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram2_run0 0 0 0 7 (51798146608593) true).map Grid.toRows)
private def box27477_9_gram2_right : Option (Grid 12) := box27477_9_gram2_rightRows.map Grid.ofRows
private theorem box27477_9_gram2_right_eq : splitChild? row27477Orientation.signs box27477_9_gram2_run0 0 0 0 7 (51798146608593) true = box27477_9_gram2_right := by decide +kernel

private def box27477_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram2_left.bind (run row27477Orientation.signs 32 0x9162965295329132613221303210639732979265976476936593927352739653763263215321956073502130321063956094976495735273907350736521602150219670957053707350213073203210507376539231632153216021502195402130954154709270327097407320))).map Grid.toRows)
private def box27477_9_gram3_run0 : Option (Grid 12) := box27477_9_gram3_run0Rows.map Grid.ofRows
private theorem box27477_9_gram3_run0_eq : (box27477_9_gram2_left.bind (run row27477Orientation.signs 32 0x9162965295329132613221303210639732979265976476936593927352739653763263215321956073502130321063956094976495735273907350736521602150219670957053707350213073203210507376539231632153216021502195402130954154709270327097407320)) = box27477_9_gram3_run0 := by decide +kernel

private def box27477_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram3_run0.bind (run row27477Orientation.signs 23 0x91629652953291326132213032106397329792659764769365939273527396537632632153219560735021303210))).map Grid.toRows)
private def box27477_9_gram3_run32 : Option (Grid 12) := box27477_9_gram3_run32Rows.map Grid.ofRows
private theorem box27477_9_gram3_run32_eq : (box27477_9_gram3_run0.bind (run row27477Orientation.signs 23 0x91629652953291326132213032106397329792659764769365939273527396537632632153219560735021303210)) = box27477_9_gram3_run32 := by decide +kernel

private theorem box27477_9_gram3_run : box27477_9_gram2_left.bind (run row27477Orientation.signs 55 0x9162965295329132613221303210639732979265976476936593927352739653763263215321956073502130321063956094976495735273907350736521602150219670957053707350213073203210507376539231632153216021502195402130954154709270327097407320) = box27477_9_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 23 0x9162965295329132613221303210639732979265976476936593927352739653763263215321956073502130321063956094976495735273907350736521602150219670957053707350213073203210507376539231632153216021502195402130954154709270327097407320 box27477_9_gram3_run0_eq (box27477_9_gram3_run32_eq)

def box27477_9_gram3 : Tree 12 := .close 55 0x9162965295329132613221303210639732979265976476936593927352739653763263215321956073502130321063956094976495735273907350736521602150219670957053707350213073203210507376539231632153216021502195402130954154709270327097407320
private theorem box27477_9_gram3_checked : box27477_9_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_9_gram3_run (by decide +kernel)

private def box27477_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram2_right.bind (run row27477Orientation.signs 13 0x9764502196702130762060949573607295419670327071307310))).map Grid.toRows)
private def box27477_9_gram4_run0 : Option (Grid 12) := box27477_9_gram4_run0Rows.map Grid.ofRows
private theorem box27477_9_gram4_run0_eq : (box27477_9_gram2_right.bind (run row27477Orientation.signs 13 0x9764502196702130762060949573607295419670327071307310)) = box27477_9_gram4_run0 := by decide +kernel

private theorem box27477_9_gram4_run : box27477_9_gram2_right.bind (run row27477Orientation.signs 13 0x9764502196702130762060949573607295419670327071307310) = box27477_9_gram4_run0 :=
  box27477_9_gram4_run0_eq

private def box27477_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram4_run0 0 0 1 7 (-132326938760859) false).map Grid.toRows)
private def box27477_9_gram4_left : Option (Grid 12) := box27477_9_gram4_leftRows.map Grid.ofRows
private theorem box27477_9_gram4_left_eq : splitChild? row27477Orientation.signs box27477_9_gram4_run0 0 0 1 7 (-132326938760859) false = box27477_9_gram4_left := by decide +kernel

private def box27477_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram4_run0 0 0 1 7 (-132326938760859) true).map Grid.toRows)
private def box27477_9_gram4_right : Option (Grid 12) := box27477_9_gram4_rightRows.map Grid.ofRows
private theorem box27477_9_gram4_right_eq : splitChild? row27477Orientation.signs box27477_9_gram4_run0 0 0 1 7 (-132326938760859) true = box27477_9_gram4_right := by decide +kernel

private def box27477_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram4_left.bind (run row27477Orientation.signs 20 0x94609640609490736072706240317690967043507620609497649073507360725471437176217310))).map Grid.toRows)
private def box27477_9_gram5_run0 : Option (Grid 12) := box27477_9_gram5_run0Rows.map Grid.ofRows
private theorem box27477_9_gram5_run0_eq : (box27477_9_gram4_left.bind (run row27477Orientation.signs 20 0x94609640609490736072706240317690967043507620609497649073507360725471437176217310)) = box27477_9_gram5_run0 := by decide +kernel

private theorem box27477_9_gram5_run : box27477_9_gram4_left.bind (run row27477Orientation.signs 20 0x94609640609490736072706240317690967043507620609497649073507360725471437176217310) = box27477_9_gram5_run0 :=
  box27477_9_gram5_run0_eq

def box27477_9_gram5 : Tree 12 := .close 20 0x94609640609490736072706240317690967043507620609497649073507360725471437176217310
private theorem box27477_9_gram5_checked : box27477_9_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_9_gram5_run (by decide +kernel)

private def box27477_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram4_right.bind (run row27477Orientation.signs 16 0x9764925353414031967043505061762060949264425140314350426554714371))).map Grid.toRows)
private def box27477_9_gram6_run0 : Option (Grid 12) := box27477_9_gram6_run0Rows.map Grid.ofRows
private theorem box27477_9_gram6_run0_eq : (box27477_9_gram4_right.bind (run row27477Orientation.signs 16 0x9764925353414031967043505061762060949264425140314350426554714371)) = box27477_9_gram6_run0 := by decide +kernel

private theorem box27477_9_gram6_run : box27477_9_gram4_right.bind (run row27477Orientation.signs 16 0x9764925353414031967043505061762060949264425140314350426554714371) = box27477_9_gram6_run0 :=
  box27477_9_gram6_run0_eq

private def box27477_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram6_run0 0 0 0 7 (66038516481932) false).map Grid.toRows)
private def box27477_9_gram6_left : Option (Grid 12) := box27477_9_gram6_leftRows.map Grid.ofRows
private theorem box27477_9_gram6_left_eq : splitChild? row27477Orientation.signs box27477_9_gram6_run0 0 0 0 7 (66038516481932) false = box27477_9_gram6_left := by decide +kernel

private def box27477_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram6_run0 0 0 0 7 (66038516481932) true).map Grid.toRows)
private def box27477_9_gram6_right : Option (Grid 12) := box27477_9_gram6_rightRows.map Grid.ofRows
private theorem box27477_9_gram6_right_eq : splitChild? row27477Orientation.signs box27477_9_gram6_run0 0 0 0 7 (66038516481932) true = box27477_9_gram6_right := by decide +kernel

private def box27477_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram6_left.bind (run row27477Orientation.signs 32 0x319291529532913253419270435091302130321052979176617497649264907350739672907242515341502192704270435021307620321052976094976492649073967290724251403176216021502192704350954021306174976492649573507396704270327076207310))).map Grid.toRows)
private def box27477_9_gram7_run0 : Option (Grid 12) := box27477_9_gram7_run0Rows.map Grid.ofRows
private theorem box27477_9_gram7_run0_eq : (box27477_9_gram6_left.bind (run row27477Orientation.signs 32 0x319291529532913253419270435091302130321052979176617497649264907350739672907242515341502192704270435021307620321052976094976492649073967290724251403176216021502192704350954021306174976492649573507396704270327076207310)) = box27477_9_gram7_run0 := by decide +kernel

private def box27477_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram7_run0.bind (run row27477Orientation.signs 22 0x3192915295329132534192704350913021303210529791766174976492649073507396729072425153415021))).map Grid.toRows)
private def box27477_9_gram7_run32 : Option (Grid 12) := box27477_9_gram7_run32Rows.map Grid.ofRows
private theorem box27477_9_gram7_run32_eq : (box27477_9_gram7_run0.bind (run row27477Orientation.signs 22 0x3192915295329132534192704350913021303210529791766174976492649073507396729072425153415021)) = box27477_9_gram7_run32 := by decide +kernel

private theorem box27477_9_gram7_run : box27477_9_gram6_left.bind (run row27477Orientation.signs 54 0x319291529532913253419270435091302130321052979176617497649264907350739672907242515341502192704270435021307620321052976094976492649073967290724251403176216021502192704350954021306174976492649573507396704270327076207310) = box27477_9_gram7_run32 :=
  run_from_eq row27477Orientation.signs 32 22 0x319291529532913253419270435091302130321052979176617497649264907350739672907242515341502192704270435021307620321052976094976492649073967290724251403176216021502192704350954021306174976492649573507396704270327076207310 box27477_9_gram7_run0_eq (box27477_9_gram7_run32_eq)

def box27477_9_gram7 : Tree 12 := .close 54 0x319291529532913253419270435091302130321052979176617497649264907350739672907242515341502192704270435021307620321052976094976492649073967290724251403176216021502192704350954021306174976492649573507396704270327076207310
private theorem box27477_9_gram7_checked : box27477_9_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_9_gram7_run (by decide +kernel)

private def box27477_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram6_right.bind (run row27477Orientation.signs 8 0x70969764907396726072927076207310))).map Grid.toRows)
private def box27477_9_gram8_run0 : Option (Grid 12) := box27477_9_gram8_run0Rows.map Grid.ofRows
private theorem box27477_9_gram8_run0_eq : (box27477_9_gram6_right.bind (run row27477Orientation.signs 8 0x70969764907396726072927076207310)) = box27477_9_gram8_run0 := by decide +kernel

private theorem box27477_9_gram8_run : box27477_9_gram6_right.bind (run row27477Orientation.signs 8 0x70969764907396726072927076207310) = box27477_9_gram8_run0 :=
  box27477_9_gram8_run0_eq

def box27477_9_gram8 : Tree 12 := .close 8 0x70969764907396726072927076207310
private theorem box27477_9_gram8_checked : box27477_9_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27477_9_gram8_run (by decide +kernel)

def box27477_9_gram6 : Tree 12 := .split 16 0x9764925353414031967043505061762060949264425140314350426554714371 0 7 (66038516481932) box27477_9_gram7 box27477_9_gram8
private theorem box27477_9_gram6_checked : box27477_9_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_9_gram6_run box27477_9_gram6_left_eq box27477_9_gram6_right_eq box27477_9_gram7_checked box27477_9_gram8_checked

def box27477_9_gram4 : Tree 12 := .split 13 0x9764502196702130762060949573607295419670327071307310 1 7 (-132326938760859) box27477_9_gram5 box27477_9_gram6
private theorem box27477_9_gram4_checked : box27477_9_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_9_gram4_run box27477_9_gram4_left_eq box27477_9_gram4_right_eq box27477_9_gram5_checked box27477_9_gram6_checked

def box27477_9_gram2 : Tree 12 := .split 5 0x60217653637254717130 0 7 (51798146608593) box27477_9_gram3 box27477_9_gram4
private theorem box27477_9_gram2_checked : box27477_9_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_9_gram2_run box27477_9_gram2_left_eq box27477_9_gram2_right_eq box27477_9_gram3_checked box27477_9_gram4_checked

private def box27477_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram1_right.bind (run row27477Orientation.signs 23 0x65939573657363725341769032709650435095407620731060946072547143715071954170319670547071307310))).map Grid.toRows)
private def box27477_9_gram9_run0 : Option (Grid 12) := box27477_9_gram9_run0Rows.map Grid.ofRows
private theorem box27477_9_gram9_run0_eq : (box27477_9_gram1_right.bind (run row27477Orientation.signs 23 0x65939573657363725341769032709650435095407620731060946072547143715071954170319670547071307310)) = box27477_9_gram9_run0 := by decide +kernel

private theorem box27477_9_gram9_run : box27477_9_gram1_right.bind (run row27477Orientation.signs 23 0x65939573657363725341769032709650435095407620731060946072547143715071954170319670547071307310) = box27477_9_gram9_run0 :=
  box27477_9_gram9_run0_eq

def box27477_9_gram9 : Tree 12 := .close 23 0x65939573657363725341769032709650435095407620731060946072547143715071954170319670547071307310
private theorem box27477_9_gram9_checked : box27477_9_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_9_gram9_run (by decide +kernel)

def box27477_9_gram1 : Tree 12 := .split 7 0x9173765363727321327170417621 0 7 (80278886355272) box27477_9_gram2 box27477_9_gram9
private theorem box27477_9_gram1_checked : box27477_9_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_9_gram1_run box27477_9_gram1_left_eq box27477_9_gram1_right_eq box27477_9_gram2_checked box27477_9_gram9_checked

private def box27477_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_9_gram10_run0 : Option (Grid 12) := box27477_9_gram10_run0Rows.map Grid.ofRows
private theorem box27477_9_gram10_run0_eq : (box27477_9_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_9_gram10_run0 := by decide +kernel

private theorem box27477_9_gram10_run : box27477_9_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_9_gram10_run0 :=
  box27477_9_gram10_run0_eq

private def box27477_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram10_run0 0 0 0 7 (88534037441002) false).map Grid.toRows)
private def box27477_9_gram10_left : Option (Grid 12) := box27477_9_gram10_leftRows.map Grid.ofRows
private theorem box27477_9_gram10_left_eq : splitChild? row27477Orientation.signs box27477_9_gram10_run0 0 0 0 7 (88534037441002) false = box27477_9_gram10_left := by decide +kernel

private def box27477_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram10_run0 0 0 0 7 (88534037441002) true).map Grid.toRows)
private def box27477_9_gram10_right : Option (Grid 12) := box27477_9_gram10_rightRows.map Grid.ofRows
private theorem box27477_9_gram10_right_eq : splitChild? row27477Orientation.signs box27477_9_gram10_run0 0 0 0 7 (88534037441002) true = box27477_9_gram10_right := by decide +kernel

private theorem box27477_9_gram11_run : box27477_9_gram10_left.bind (run row27477Orientation.signs 0 0x0) = box27477_9_gram10_left :=
  run_from_zero row27477Orientation.signs 0 box27477_9_gram10_left

private def box27477_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram10_left 0 0 1 7 (-77551775000372) false).map Grid.toRows)
private def box27477_9_gram11_left : Option (Grid 12) := box27477_9_gram11_leftRows.map Grid.ofRows
private theorem box27477_9_gram11_left_eq : splitChild? row27477Orientation.signs box27477_9_gram10_left 0 0 1 7 (-77551775000372) false = box27477_9_gram11_left := by decide +kernel

private def box27477_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram10_left 0 0 1 7 (-77551775000372) true).map Grid.toRows)
private def box27477_9_gram11_right : Option (Grid 12) := box27477_9_gram11_rightRows.map Grid.ofRows
private theorem box27477_9_gram11_right_eq : splitChild? row27477Orientation.signs box27477_9_gram10_left 0 0 1 7 (-77551775000372) true = box27477_9_gram11_right := by decide +kernel

private theorem box27477_9_gram12_run : box27477_9_gram11_left.bind (run row27477Orientation.signs 0 0x0) = box27477_9_gram11_left :=
  run_from_zero row27477Orientation.signs 0 box27477_9_gram11_left

private def box27477_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram11_left 0 0 0 7 (55925722151458) false).map Grid.toRows)
private def box27477_9_gram12_left : Option (Grid 12) := box27477_9_gram12_leftRows.map Grid.ofRows
private theorem box27477_9_gram12_left_eq : splitChild? row27477Orientation.signs box27477_9_gram11_left 0 0 0 7 (55925722151458) false = box27477_9_gram12_left := by decide +kernel

private def box27477_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram11_left 0 0 0 7 (55925722151458) true).map Grid.toRows)
private def box27477_9_gram12_right : Option (Grid 12) := box27477_9_gram12_rightRows.map Grid.ofRows
private theorem box27477_9_gram12_right_eq : splitChild? row27477Orientation.signs box27477_9_gram11_left 0 0 0 7 (55925722151458) true = box27477_9_gram12_right := by decide +kernel

private def box27477_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310))).map Grid.toRows)
private def box27477_9_gram13_run0 : Option (Grid 12) := box27477_9_gram13_run0Rows.map Grid.ofRows
private theorem box27477_9_gram13_run0_eq : (box27477_9_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310)) = box27477_9_gram13_run0 := by decide +kernel

private theorem box27477_9_gram13_run : box27477_9_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310) = box27477_9_gram13_run0 :=
  box27477_9_gram13_run0_eq

def box27477_9_gram13 : Tree 12 := .close 6 0x307173203210213032707310
private theorem box27477_9_gram13_checked : box27477_9_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27477_9_gram13_run (by decide +kernel)

private def box27477_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram12_right.bind (run row27477Orientation.signs 5 0x60727640609496707640))).map Grid.toRows)
private def box27477_9_gram14_run0 : Option (Grid 12) := box27477_9_gram14_run0Rows.map Grid.ofRows
private theorem box27477_9_gram14_run0_eq : (box27477_9_gram12_right.bind (run row27477Orientation.signs 5 0x60727640609496707640)) = box27477_9_gram14_run0 := by decide +kernel

private theorem box27477_9_gram14_run : box27477_9_gram12_right.bind (run row27477Orientation.signs 5 0x60727640609496707640) = box27477_9_gram14_run0 :=
  box27477_9_gram14_run0_eq

private def box27477_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram14_run0 0 0 1 7 (-97087431272391) false).map Grid.toRows)
private def box27477_9_gram14_left : Option (Grid 12) := box27477_9_gram14_leftRows.map Grid.ofRows
private theorem box27477_9_gram14_left_eq : splitChild? row27477Orientation.signs box27477_9_gram14_run0 0 0 1 7 (-97087431272391) false = box27477_9_gram14_left := by decide +kernel

private def box27477_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram14_run0 0 0 1 7 (-97087431272391) true).map Grid.toRows)
private def box27477_9_gram14_right : Option (Grid 12) := box27477_9_gram14_rightRows.map Grid.ofRows
private theorem box27477_9_gram14_right_eq : splitChild? row27477Orientation.signs box27477_9_gram14_run0 0 0 1 7 (-97087431272391) true = box27477_9_gram14_right := by decide +kernel

private def box27477_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram14_left.bind (run row27477Orientation.signs 2 0x42655471))).map Grid.toRows)
private def box27477_9_gram15_run0 : Option (Grid 12) := box27477_9_gram15_run0Rows.map Grid.ofRows
private theorem box27477_9_gram15_run0_eq : (box27477_9_gram14_left.bind (run row27477Orientation.signs 2 0x42655471)) = box27477_9_gram15_run0 := by decide +kernel

private theorem box27477_9_gram15_run : box27477_9_gram14_left.bind (run row27477Orientation.signs 2 0x42655471) = box27477_9_gram15_run0 :=
  box27477_9_gram15_run0_eq

private def box27477_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram15_run0 0 0 0 7 (72229879796230) false).map Grid.toRows)
private def box27477_9_gram15_left : Option (Grid 12) := box27477_9_gram15_leftRows.map Grid.ofRows
private theorem box27477_9_gram15_left_eq : splitChild? row27477Orientation.signs box27477_9_gram15_run0 0 0 0 7 (72229879796230) false = box27477_9_gram15_left := by decide +kernel

private def box27477_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_9_gram15_run0 0 0 0 7 (72229879796230) true).map Grid.toRows)
private def box27477_9_gram15_right : Option (Grid 12) := box27477_9_gram15_rightRows.map Grid.ofRows
private theorem box27477_9_gram15_right_eq : splitChild? row27477Orientation.signs box27477_9_gram15_run0 0 0 0 7 (72229879796230) true = box27477_9_gram15_right := by decide +kernel

private def box27477_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram15_left.bind (run row27477Orientation.signs 32 0x10535392953250715341953092305310321052979076976492646072706243614261954163215021967043709270427076409540213076206120321091766094617440519541762097649264607250715061502196704270217076402130762060946372407132707310))).map Grid.toRows)
private def box27477_9_gram16_run0 : Option (Grid 12) := box27477_9_gram16_run0Rows.map Grid.ofRows
private theorem box27477_9_gram16_run0_eq : (box27477_9_gram15_left.bind (run row27477Orientation.signs 32 0x10535392953250715341953092305310321052979076976492646072706243614261954163215021967043709270427076409540213076206120321091766094617440519541762097649264607250715061502196704270217076402130762060946372407132707310)) = box27477_9_gram16_run0 := by decide +kernel

private def box27477_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram16_run0.bind (run row27477Orientation.signs 21 0x105353929532507153419530923053103210529790769764926460727062436142619541632150219670))).map Grid.toRows)
private def box27477_9_gram16_run32 : Option (Grid 12) := box27477_9_gram16_run32Rows.map Grid.ofRows
private theorem box27477_9_gram16_run32_eq : (box27477_9_gram16_run0.bind (run row27477Orientation.signs 21 0x105353929532507153419530923053103210529790769764926460727062436142619541632150219670)) = box27477_9_gram16_run32 := by decide +kernel

private theorem box27477_9_gram16_run : box27477_9_gram15_left.bind (run row27477Orientation.signs 53 0x10535392953250715341953092305310321052979076976492646072706243614261954163215021967043709270427076409540213076206120321091766094617440519541762097649264607250715061502196704270217076402130762060946372407132707310) = box27477_9_gram16_run32 :=
  run_from_eq row27477Orientation.signs 32 21 0x10535392953250715341953092305310321052979076976492646072706243614261954163215021967043709270427076409540213076206120321091766094617440519541762097649264607250715061502196704270217076402130762060946372407132707310 box27477_9_gram16_run0_eq (box27477_9_gram16_run32_eq)

def box27477_9_gram16 : Tree 12 := .close 53 0x10535392953250715341953092305310321052979076976492646072706243614261954163215021967043709270427076409540213076206120321091766094617440519541762097649264607250715061502196704270217076402130762060946372407132707310
private theorem box27477_9_gram16_checked : box27477_9_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27477_9_gram16_run (by decide +kernel)

private def box27477_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram15_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620))).map Grid.toRows)
private def box27477_9_gram17_run0 : Option (Grid 12) := box27477_9_gram17_run0Rows.map Grid.ofRows
private theorem box27477_9_gram17_run0_eq : (box27477_9_gram15_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620)) = box27477_9_gram17_run0 := by decide +kernel

private theorem box27477_9_gram17_run : box27477_9_gram15_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620) = box27477_9_gram17_run0 :=
  box27477_9_gram17_run0_eq

def box27477_9_gram17 : Tree 12 := .close 6 0x709697646072967076407620
private theorem box27477_9_gram17_checked : box27477_9_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box27477_9_gram17_run (by decide +kernel)

def box27477_9_gram15 : Tree 12 := .split 2 0x42655471 0 7 (72229879796230) box27477_9_gram16 box27477_9_gram17
private theorem box27477_9_gram15_checked : box27477_9_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27477_9_gram15_run box27477_9_gram15_left_eq box27477_9_gram15_right_eq box27477_9_gram16_checked box27477_9_gram17_checked

private def box27477_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram14_right.bind (run row27477Orientation.signs 22 0x7062706176517641602161202165609465746174765140515021617450715461506176512165617454717651))).map Grid.toRows)
private def box27477_9_gram18_run0 : Option (Grid 12) := box27477_9_gram18_run0Rows.map Grid.ofRows
private theorem box27477_9_gram18_run0_eq : (box27477_9_gram14_right.bind (run row27477Orientation.signs 22 0x7062706176517641602161202165609465746174765140515021617450715461506176512165617454717651)) = box27477_9_gram18_run0 := by decide +kernel

private theorem box27477_9_gram18_run : box27477_9_gram14_right.bind (run row27477Orientation.signs 22 0x7062706176517641602161202165609465746174765140515021617450715461506176512165617454717651) = box27477_9_gram18_run0 :=
  box27477_9_gram18_run0_eq

def box27477_9_gram18 : Tree 12 := .close 22 0x7062706176517641602161202165609465746174765140515021617450715461506176512165617454717651
private theorem box27477_9_gram18_checked : box27477_9_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27477_9_gram18_run (by decide +kernel)

def box27477_9_gram14 : Tree 12 := .split 5 0x60727640609496707640 1 7 (-97087431272391) box27477_9_gram15 box27477_9_gram18
private theorem box27477_9_gram14_checked : box27477_9_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27477_9_gram14_run box27477_9_gram14_left_eq box27477_9_gram14_right_eq box27477_9_gram15_checked box27477_9_gram18_checked

def box27477_9_gram12 : Tree 12 := .split 0 0x0 0 7 (55925722151458) box27477_9_gram13 box27477_9_gram14
private theorem box27477_9_gram12_checked : box27477_9_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27477_9_gram12_run box27477_9_gram12_left_eq box27477_9_gram12_right_eq box27477_9_gram13_checked box27477_9_gram14_checked

private def box27477_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram11_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_9_gram19_run0 : Option (Grid 12) := box27477_9_gram19_run0Rows.map Grid.ofRows
private theorem box27477_9_gram19_run0_eq : (box27477_9_gram11_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_9_gram19_run0 := by decide +kernel

private theorem box27477_9_gram19_run : box27477_9_gram11_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_9_gram19_run0 :=
  box27477_9_gram19_run0_eq

def box27477_9_gram19 : Tree 12 := .close 2 0x60545471
private theorem box27477_9_gram19_checked : box27477_9_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27477_9_gram19_run (by decide +kernel)

def box27477_9_gram11 : Tree 12 := .split 0 0x0 1 7 (-77551775000372) box27477_9_gram12 box27477_9_gram19
private theorem box27477_9_gram11_checked : box27477_9_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27477_9_gram11_run box27477_9_gram11_left_eq box27477_9_gram11_right_eq box27477_9_gram12_checked box27477_9_gram19_checked

private def box27477_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_9_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_9_gram20_run0 : Option (Grid 12) := box27477_9_gram20_run0Rows.map Grid.ofRows
private theorem box27477_9_gram20_run0_eq : (box27477_9_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_9_gram20_run0 := by decide +kernel

private theorem box27477_9_gram20_run : box27477_9_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_9_gram20_run0 :=
  box27477_9_gram20_run0_eq

def box27477_9_gram20 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_9_gram20_checked : box27477_9_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_9_gram20_run (by decide +kernel)

def box27477_9_gram10 : Tree 12 := .split 3 0x609496717651 0 7 (88534037441002) box27477_9_gram11 box27477_9_gram20
private theorem box27477_9_gram10_checked : box27477_9_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_9_gram10_run box27477_9_gram10_left_eq box27477_9_gram10_right_eq box27477_9_gram11_checked box27477_9_gram20_checked

def box27477_9_gram0 : Tree 12 := .split 9 0x502132102165652160212165652121656521 1 7 (-116623087544410) box27477_9_gram1 box27477_9_gram10
private theorem box27477_9_gram0_checked : box27477_9_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_9_start = true :=
  Tree.checkToFrom_split_eq box27477_9_gram0_run box27477_9_gram0_left_eq box27477_9_gram0_right_eq box27477_9_gram1_checked box27477_9_gram10_checked

def box27477_9 : CoherenceTree 12 := .box box27477_9_gram0

theorem box27477_9_checked : box27477_9.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27477_9_gram0)
    box27477_9_start_eq box27477_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
