module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27477_13_start : Option (Grid 12) := box27477_13_startRows.map Grid.ofRows
private theorem box27477_13_start_eq : (some (angleStart row27477Pattern row27477Cuts (208590549928640, 208959985835573))) = box27477_13_start := by decide +kernel

private def box27477_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_start.bind (run row27477Orientation.signs 30 0x609450619650609496505061954154734350546165216021216595737352635261526052526150616521502192306320321021656152652121509140))).map Grid.toRows)
private def box27477_13_gram0_run0 : Option (Grid 12) := box27477_13_gram0_run0Rows.map Grid.ofRows
private theorem box27477_13_gram0_run0_eq : (box27477_13_start.bind (run row27477Orientation.signs 30 0x609450619650609496505061954154734350546165216021216595737352635261526052526150616521502192306320321021656152652121509140)) = box27477_13_gram0_run0 := by decide +kernel

private theorem box27477_13_gram0_run : box27477_13_start.bind (run row27477Orientation.signs 30 0x609450619650609496505061954154734350546165216021216595737352635261526052526150616521502192306320321021656152652121509140) = box27477_13_gram0_run0 :=
  box27477_13_gram0_run0_eq

private def box27477_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram0_run0 0 0 0 7 (98520570347827) false).map Grid.toRows)
private def box27477_13_gram0_left : Option (Grid 12) := box27477_13_gram0_leftRows.map Grid.ofRows
private theorem box27477_13_gram0_left_eq : splitChild? row27477Orientation.signs box27477_13_gram0_run0 0 0 0 7 (98520570347827) false = box27477_13_gram0_left := by decide +kernel

private def box27477_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram0_run0 0 0 0 7 (98520570347827) true).map Grid.toRows)
private def box27477_13_gram0_right : Option (Grid 12) := box27477_13_gram0_rightRows.map Grid.ofRows
private theorem box27477_13_gram0_right_eq : splitChild? row27477Orientation.signs box27477_13_gram0_run0 0 0 0 7 (98520570347827) true = box27477_13_gram0_right := by decide +kernel

private theorem box27477_13_gram1_run : box27477_13_gram0_left.bind (run row27477Orientation.signs 0 0x0) = box27477_13_gram0_left :=
  run_from_zero row27477Orientation.signs 0 box27477_13_gram0_left

private def box27477_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram0_left 0 0 1 7 (-113504294565430) false).map Grid.toRows)
private def box27477_13_gram1_left : Option (Grid 12) := box27477_13_gram1_leftRows.map Grid.ofRows
private theorem box27477_13_gram1_left_eq : splitChild? row27477Orientation.signs box27477_13_gram0_left 0 0 1 7 (-113504294565430) false = box27477_13_gram1_left := by decide +kernel

private def box27477_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram0_left 0 0 1 7 (-113504294565430) true).map Grid.toRows)
private def box27477_13_gram1_right : Option (Grid 12) := box27477_13_gram1_rightRows.map Grid.ofRows
private theorem box27477_13_gram1_right_eq : splitChild? row27477Orientation.signs box27477_13_gram0_left 0 0 1 7 (-113504294565430) true = box27477_13_gram1_right := by decide +kernel

private def box27477_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram1_left.bind (run row27477Orientation.signs 4 0x9541917376217321))).map Grid.toRows)
private def box27477_13_gram2_run0 : Option (Grid 12) := box27477_13_gram2_run0Rows.map Grid.ofRows
private theorem box27477_13_gram2_run0_eq : (box27477_13_gram1_left.bind (run row27477Orientation.signs 4 0x9541917376217321)) = box27477_13_gram2_run0 := by decide +kernel

private theorem box27477_13_gram2_run : box27477_13_gram1_left.bind (run row27477Orientation.signs 4 0x9541917376217321) = box27477_13_gram2_run0 :=
  box27477_13_gram2_run0_eq

private def box27477_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram2_run0 0 0 0 7 (63101431225077) false).map Grid.toRows)
private def box27477_13_gram2_left : Option (Grid 12) := box27477_13_gram2_leftRows.map Grid.ofRows
private theorem box27477_13_gram2_left_eq : splitChild? row27477Orientation.signs box27477_13_gram2_run0 0 0 0 7 (63101431225077) false = box27477_13_gram2_left := by decide +kernel

private def box27477_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram2_run0 0 0 0 7 (63101431225077) true).map Grid.toRows)
private def box27477_13_gram2_right : Option (Grid 12) := box27477_13_gram2_rightRows.map Grid.ofRows
private theorem box27477_13_gram2_right_eq : splitChild? row27477Orientation.signs box27477_13_gram2_run0 0 0 0 7 (63101431225077) true = box27477_13_gram2_right := by decide +kernel

private def box27477_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram2_left.bind (run row27477Orientation.signs 32 0x53212130321063959764965376536521632153219570213032106395976495739653652163215321502195702130732032106395976495739653765365216321532150219570213073203210639565215321502196709570954021309573765363525471327071307320))).map Grid.toRows)
private def box27477_13_gram3_run0 : Option (Grid 12) := box27477_13_gram3_run0Rows.map Grid.ofRows
private theorem box27477_13_gram3_run0_eq : (box27477_13_gram2_left.bind (run row27477Orientation.signs 32 0x53212130321063959764965376536521632153219570213032106395976495739653652163215321502195702130732032106395976495739653765365216321532150219570213073203210639565215321502196709570954021309573765363525471327071307320)) = box27477_13_gram3_run0 := by decide +kernel

private def box27477_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram3_run0.bind (run row27477Orientation.signs 21 0x532121303210639597649653765365216321532195702130321063959764957396536521632153215021))).map Grid.toRows)
private def box27477_13_gram3_run32 : Option (Grid 12) := box27477_13_gram3_run32Rows.map Grid.ofRows
private theorem box27477_13_gram3_run32_eq : (box27477_13_gram3_run0.bind (run row27477Orientation.signs 21 0x532121303210639597649653765365216321532195702130321063959764957396536521632153215021)) = box27477_13_gram3_run32 := by decide +kernel

private theorem box27477_13_gram3_run : box27477_13_gram2_left.bind (run row27477Orientation.signs 53 0x53212130321063959764965376536521632153219570213032106395976495739653652163215321502195702130732032106395976495739653765365216321532150219570213073203210639565215321502196709570954021309573765363525471327071307320) = box27477_13_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 21 0x53212130321063959764965376536521632153219570213032106395976495739653652163215321502195702130732032106395976495739653765365216321532150219570213073203210639565215321502196709570954021309573765363525471327071307320 box27477_13_gram3_run0_eq (box27477_13_gram3_run32_eq)

private def box27477_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram3_run32 0 0 1 7 (-136273124891341) false).map Grid.toRows)
private def box27477_13_gram3_left : Option (Grid 12) := box27477_13_gram3_leftRows.map Grid.ofRows
private theorem box27477_13_gram3_left_eq : splitChild? row27477Orientation.signs box27477_13_gram3_run32 0 0 1 7 (-136273124891341) false = box27477_13_gram3_left := by decide +kernel

private def box27477_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram3_run32 0 0 1 7 (-136273124891341) true).map Grid.toRows)
private def box27477_13_gram3_right : Option (Grid 12) := box27477_13_gram3_rightRows.map Grid.ofRows
private theorem box27477_13_gram3_right_eq : splitChild? row27477Orientation.signs box27477_13_gram3_run32 0 0 1 7 (-136273124891341) true = box27477_13_gram3_right := by decide +kernel

private def box27477_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram3_left.bind (run row27477Orientation.signs 13 0x3287739663959764769365939673957376536372827176217321))).map Grid.toRows)
private def box27477_13_gram4_run0 : Option (Grid 12) := box27477_13_gram4_run0Rows.map Grid.ofRows
private theorem box27477_13_gram4_run0_eq : (box27477_13_gram3_left.bind (run row27477Orientation.signs 13 0x3287739663959764769365939673957376536372827176217321)) = box27477_13_gram4_run0 := by decide +kernel

private theorem box27477_13_gram4_run : box27477_13_gram3_left.bind (run row27477Orientation.signs 13 0x3287739663959764769365939673957376536372827176217321) = box27477_13_gram4_run0 :=
  box27477_13_gram4_run0_eq

def box27477_13_gram4 : Tree 12 := .close 13 0x3287739663959764769365939673957376536372827176217321
private theorem box27477_13_gram4_checked : box27477_13_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27477_13_gram4_run (by decide +kernel)

private def box27477_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram3_right.bind (run row27477Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27477_13_gram5_run0 : Option (Grid 12) := box27477_13_gram5_run0Rows.map Grid.ofRows
private theorem box27477_13_gram5_run0_eq : (box27477_13_gram3_right.bind (run row27477Orientation.signs 1 0x5471)) = box27477_13_gram5_run0 := by decide +kernel

private theorem box27477_13_gram5_run : box27477_13_gram3_right.bind (run row27477Orientation.signs 1 0x5471) = box27477_13_gram5_run0 :=
  box27477_13_gram5_run0_eq

private def box27477_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram5_run0 0 0 0 7 (45391861663702) false).map Grid.toRows)
private def box27477_13_gram5_left : Option (Grid 12) := box27477_13_gram5_leftRows.map Grid.ofRows
private theorem box27477_13_gram5_left_eq : splitChild? row27477Orientation.signs box27477_13_gram5_run0 0 0 0 7 (45391861663702) false = box27477_13_gram5_left := by decide +kernel

private def box27477_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram5_run0 0 0 0 7 (45391861663702) true).map Grid.toRows)
private def box27477_13_gram5_right : Option (Grid 12) := box27477_13_gram5_rightRows.map Grid.ofRows
private theorem box27477_13_gram5_right_eq : splitChild? row27477Orientation.signs box27477_13_gram5_run0 0 0 0 7 (45391861663702) true = box27477_13_gram5_right := by decide +kernel

private def box27477_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram5_left.bind (run row27477Orientation.signs 11 0x32656394659395735273637243717621537071307320))).map Grid.toRows)
private def box27477_13_gram6_run0 : Option (Grid 12) := box27477_13_gram6_run0Rows.map Grid.ofRows
private theorem box27477_13_gram6_run0_eq : (box27477_13_gram5_left.bind (run row27477Orientation.signs 11 0x32656394659395735273637243717621537071307320)) = box27477_13_gram6_run0 := by decide +kernel

private theorem box27477_13_gram6_run : box27477_13_gram5_left.bind (run row27477Orientation.signs 11 0x32656394659395735273637243717621537071307320) = box27477_13_gram6_run0 :=
  box27477_13_gram6_run0_eq

def box27477_13_gram6 : Tree 12 := .close 11 0x32656394659395735273637243717621537071307320
private theorem box27477_13_gram6_checked : box27477_13_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27477_13_gram6_run (by decide +kernel)

private def box27477_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram5_right.bind (run row27477Orientation.signs 23 0x63953210927342515021735021303210213073203210976492645073965376534251632153215021957021303270))).map Grid.toRows)
private def box27477_13_gram7_run0 : Option (Grid 12) := box27477_13_gram7_run0Rows.map Grid.ofRows
private theorem box27477_13_gram7_run0_eq : (box27477_13_gram5_right.bind (run row27477Orientation.signs 23 0x63953210927342515021735021303210213073203210976492645073965376534251632153215021957021303270)) = box27477_13_gram7_run0 := by decide +kernel

private theorem box27477_13_gram7_run : box27477_13_gram5_right.bind (run row27477Orientation.signs 23 0x63953210927342515021735021303210213073203210976492645073965376534251632153215021957021303270) = box27477_13_gram7_run0 :=
  box27477_13_gram7_run0_eq

private def box27477_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram7_run0 0 0 1 7 (-124888709728386) false).map Grid.toRows)
private def box27477_13_gram7_left : Option (Grid 12) := box27477_13_gram7_leftRows.map Grid.ofRows
private theorem box27477_13_gram7_left_eq : splitChild? row27477Orientation.signs box27477_13_gram7_run0 0 0 1 7 (-124888709728386) false = box27477_13_gram7_left := by decide +kernel

private def box27477_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram7_run0 0 0 1 7 (-124888709728386) true).map Grid.toRows)
private def box27477_13_gram7_right : Option (Grid 12) := box27477_13_gram7_rightRows.map Grid.ofRows
private theorem box27477_13_gram7_right_eq : splitChild? row27477Orientation.signs box27477_13_gram7_run0 0 0 1 7 (-124888709728386) true = box27477_13_gram7_right := by decide +kernel

private def box27477_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram7_left.bind (run row27477Orientation.signs 29 0x97637392763263212130612032976395609461749264907342514051534142314031435095409764957390735073765363725471437176217321))).map Grid.toRows)
private def box27477_13_gram8_run0 : Option (Grid 12) := box27477_13_gram8_run0Rows.map Grid.ofRows
private theorem box27477_13_gram8_run0_eq : (box27477_13_gram7_left.bind (run row27477Orientation.signs 29 0x97637392763263212130612032976395609461749264907342514051534142314031435095409764957390735073765363725471437176217321)) = box27477_13_gram8_run0 := by decide +kernel

private theorem box27477_13_gram8_run : box27477_13_gram7_left.bind (run row27477Orientation.signs 29 0x97637392763263212130612032976395609461749264907342514051534142314031435095409764957390735073765363725471437176217321) = box27477_13_gram8_run0 :=
  box27477_13_gram8_run0_eq

def box27477_13_gram8 : Tree 12 := .close 29 0x97637392763263212130612032976395609461749264907342514051534142314031435095409764957390735073765363725471437176217321
private theorem box27477_13_gram8_checked : box27477_13_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27477_13_gram8_run (by decide +kernel)

private def box27477_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram7_right.bind (run row27477Orientation.signs 32 0x7632736132617641762121306120329763956094617497649264769365939573907396537653739297329532425140515341652163214350426561749264615254714371527142715071))).map Grid.toRows)
private def box27477_13_gram9_run0 : Option (Grid 12) := box27477_13_gram9_run0Rows.map Grid.ofRows
private theorem box27477_13_gram9_run0_eq : (box27477_13_gram7_right.bind (run row27477Orientation.signs 32 0x7632736132617641762121306120329763956094617497649264769365939573907396537653739297329532425140515341652163214350426561749264615254714371527142715071)) = box27477_13_gram9_run0 := by decide +kernel

private def box27477_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram9_run0.bind (run row27477Orientation.signs 5 0x76327361326176417621))).map Grid.toRows)
private def box27477_13_gram9_run32 : Option (Grid 12) := box27477_13_gram9_run32Rows.map Grid.ofRows
private theorem box27477_13_gram9_run32_eq : (box27477_13_gram9_run0.bind (run row27477Orientation.signs 5 0x76327361326176417621)) = box27477_13_gram9_run32 := by decide +kernel

private theorem box27477_13_gram9_run : box27477_13_gram7_right.bind (run row27477Orientation.signs 37 0x7632736132617641762121306120329763956094617497649264769365939573907396537653739297329532425140515341652163214350426561749264615254714371527142715071) = box27477_13_gram9_run32 :=
  run_from_eq row27477Orientation.signs 32 5 0x7632736132617641762121306120329763956094617497649264769365939573907396537653739297329532425140515341652163214350426561749264615254714371527142715071 box27477_13_gram9_run0_eq (box27477_13_gram9_run32_eq)

def box27477_13_gram9 : Tree 12 := .close 37 0x7632736132617641762121306120329763956094617497649264769365939573907396537653739297329532425140515341652163214350426561749264615254714371527142715071
private theorem box27477_13_gram9_checked : box27477_13_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27477_13_gram9_run (by decide +kernel)

def box27477_13_gram7 : Tree 12 := .split 23 0x63953210927342515021735021303210213073203210976492645073965376534251632153215021957021303270 1 7 (-124888709728386) box27477_13_gram8 box27477_13_gram9
private theorem box27477_13_gram7_checked : box27477_13_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27477_13_gram7_run box27477_13_gram7_left_eq box27477_13_gram7_right_eq box27477_13_gram8_checked box27477_13_gram9_checked

def box27477_13_gram5 : Tree 12 := .split 1 0x5471 0 7 (45391861663702) box27477_13_gram6 box27477_13_gram7
private theorem box27477_13_gram5_checked : box27477_13_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27477_13_gram5_run box27477_13_gram5_left_eq box27477_13_gram5_right_eq box27477_13_gram6_checked box27477_13_gram7_checked

def box27477_13_gram3 : Tree 12 := .split 53 0x53212130321063959764965376536521632153219570213032106395976495739653652163215321502195702130732032106395976495739653765365216321532150219570213073203210639565215321502196709570954021309573765363525471327071307320 1 7 (-136273124891341) box27477_13_gram4 box27477_13_gram5
private theorem box27477_13_gram3_checked : box27477_13_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27477_13_gram3_run box27477_13_gram3_left_eq box27477_13_gram3_right_eq box27477_13_gram4_checked box27477_13_gram5_checked

private def box27477_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram2_right.bind (run row27477Orientation.signs 25 0x9764967240319270435097645061967063946094976492647653925342519650635095404265957360725471437171307310))).map Grid.toRows)
private def box27477_13_gram10_run0 : Option (Grid 12) := box27477_13_gram10_run0Rows.map Grid.ofRows
private theorem box27477_13_gram10_run0_eq : (box27477_13_gram2_right.bind (run row27477Orientation.signs 25 0x9764967240319270435097645061967063946094976492647653925342519650635095404265957360725471437171307310)) = box27477_13_gram10_run0 := by decide +kernel

private theorem box27477_13_gram10_run : box27477_13_gram2_right.bind (run row27477Orientation.signs 25 0x9764967240319270435097645061967063946094976492647653925342519650635095404265957360725471437171307310) = box27477_13_gram10_run0 :=
  box27477_13_gram10_run0_eq

private def box27477_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram10_run0 0 0 0 7 (80811000786452) false).map Grid.toRows)
private def box27477_13_gram10_left : Option (Grid 12) := box27477_13_gram10_leftRows.map Grid.ofRows
private theorem box27477_13_gram10_left_eq : splitChild? row27477Orientation.signs box27477_13_gram10_run0 0 0 0 7 (80811000786452) false = box27477_13_gram10_left := by decide +kernel

private def box27477_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_13_gram10_run0 0 0 0 7 (80811000786452) true).map Grid.toRows)
private def box27477_13_gram10_right : Option (Grid 12) := box27477_13_gram10_rightRows.map Grid.ofRows
private theorem box27477_13_gram10_right_eq : splitChild? row27477Orientation.signs box27477_13_gram10_run0 0 0 0 7 (80811000786452) true = box27477_13_gram10_right := by decide +kernel

private def box27477_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram10_left.bind (run row27477Orientation.signs 32 0x7096907376926072769092706094976492649073769296729072607292704270764060949764926490739672907240319270427043507640762060949764926490735061425140319670435076204265609497649073547143719670713076207310))).map Grid.toRows)
private def box27477_13_gram11_run0 : Option (Grid 12) := box27477_13_gram11_run0Rows.map Grid.ofRows
private theorem box27477_13_gram11_run0_eq : (box27477_13_gram10_left.bind (run row27477Orientation.signs 32 0x7096907376926072769092706094976492649073769296729072607292704270764060949764926490739672907240319270427043507640762060949764926490735061425140319670435076204265609497649073547143719670713076207310)) = box27477_13_gram11_run0 := by decide +kernel

private def box27477_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram11_run0.bind (run row27477Orientation.signs 17 0x70969073769260727690927060949764926490737692967290726072927042707640))).map Grid.toRows)
private def box27477_13_gram11_run32 : Option (Grid 12) := box27477_13_gram11_run32Rows.map Grid.ofRows
private theorem box27477_13_gram11_run32_eq : (box27477_13_gram11_run0.bind (run row27477Orientation.signs 17 0x70969073769260727690927060949764926490737692967290726072927042707640)) = box27477_13_gram11_run32 := by decide +kernel

private theorem box27477_13_gram11_run : box27477_13_gram10_left.bind (run row27477Orientation.signs 49 0x7096907376926072769092706094976492649073769296729072607292704270764060949764926490739672907240319270427043507640762060949764926490735061425140319670435076204265609497649073547143719670713076207310) = box27477_13_gram11_run32 :=
  run_from_eq row27477Orientation.signs 32 17 0x7096907376926072769092706094976492649073769296729072607292704270764060949764926490739672907240319270427043507640762060949764926490735061425140319670435076204265609497649073547143719670713076207310 box27477_13_gram11_run0_eq (box27477_13_gram11_run32_eq)

def box27477_13_gram11 : Tree 12 := .close 49 0x7096907376926072769092706094976492649073769296729072607292704270764060949764926490739672907240319270427043507640762060949764926490735061425140319670435076204265609497649073547143719670713076207310
private theorem box27477_13_gram11_checked : box27477_13_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box27477_13_gram11_run (by decide +kernel)

private def box27477_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram10_right.bind (run row27477Orientation.signs 9 0x976396726372973292703270764076207310))).map Grid.toRows)
private def box27477_13_gram12_run0 : Option (Grid 12) := box27477_13_gram12_run0Rows.map Grid.ofRows
private theorem box27477_13_gram12_run0_eq : (box27477_13_gram10_right.bind (run row27477Orientation.signs 9 0x976396726372973292703270764076207310)) = box27477_13_gram12_run0 := by decide +kernel

private theorem box27477_13_gram12_run : box27477_13_gram10_right.bind (run row27477Orientation.signs 9 0x976396726372973292703270764076207310) = box27477_13_gram12_run0 :=
  box27477_13_gram12_run0_eq

def box27477_13_gram12 : Tree 12 := .close 9 0x976396726372973292703270764076207310
private theorem box27477_13_gram12_checked : box27477_13_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_13_gram12_run (by decide +kernel)

def box27477_13_gram10 : Tree 12 := .split 25 0x9764967240319270435097645061967063946094976492647653925342519650635095404265957360725471437171307310 0 7 (80811000786452) box27477_13_gram11 box27477_13_gram12
private theorem box27477_13_gram10_checked : box27477_13_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_13_gram10_run box27477_13_gram10_left_eq box27477_13_gram10_right_eq box27477_13_gram11_checked box27477_13_gram12_checked

def box27477_13_gram2 : Tree 12 := .split 4 0x9541917376217321 0 7 (63101431225077) box27477_13_gram3 box27477_13_gram10
private theorem box27477_13_gram2_checked : box27477_13_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_13_gram2_run box27477_13_gram2_left_eq box27477_13_gram2_right_eq box27477_13_gram3_checked box27477_13_gram10_checked

private def box27477_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram1_right.bind (run row27477Orientation.signs 32 0x219391639152953253615261326192316521632132106395216561749264916461529532536152617651425195419631923165216321321091766395426521656174926461525471546152617651425176419541963165216321532195403210917642652165639461747164615254715461526150617651502196706174716476517641))).map Grid.toRows)
private def box27477_13_gram13_run0 : Option (Grid 12) := box27477_13_gram13_run0Rows.map Grid.ofRows
private theorem box27477_13_gram13_run0_eq : (box27477_13_gram1_right.bind (run row27477Orientation.signs 32 0x219391639152953253615261326192316521632132106395216561749264916461529532536152617651425195419631923165216321321091766395426521656174926461525471546152617651425176419541963165216321532195403210917642652165639461747164615254715461526150617651502196706174716476517641)) = box27477_13_gram13_run0 := by decide +kernel

private def box27477_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram13_run0.bind (run row27477Orientation.signs 32 0x2193916391529532536152613261923165216321321063952165617492649164615295325361526176514251954196319231652163213210917663954265216561749264))).map Grid.toRows)
private def box27477_13_gram13_run32 : Option (Grid 12) := box27477_13_gram13_run32Rows.map Grid.ofRows
private theorem box27477_13_gram13_run32_eq : (box27477_13_gram13_run0.bind (run row27477Orientation.signs 32 0x2193916391529532536152613261923165216321321063952165617492649164615295325361526176514251954196319231652163213210917663954265216561749264)) = box27477_13_gram13_run32 := by decide +kernel

private def box27477_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram13_run32.bind (run row27477Orientation.signs 2 0x21939163))).map Grid.toRows)
private def box27477_13_gram13_run64 : Option (Grid 12) := box27477_13_gram13_run64Rows.map Grid.ofRows
private theorem box27477_13_gram13_run64_eq : (box27477_13_gram13_run32.bind (run row27477Orientation.signs 2 0x21939163)) = box27477_13_gram13_run64 := by decide +kernel

private theorem box27477_13_gram13_run : box27477_13_gram1_right.bind (run row27477Orientation.signs 66 0x219391639152953253615261326192316521632132106395216561749264916461529532536152617651425195419631923165216321321091766395426521656174926461525471546152617651425176419541963165216321532195403210917642652165639461747164615254715461526150617651502196706174716476517641) = box27477_13_gram13_run64 :=
  run_from_eq row27477Orientation.signs 32 34 0x219391639152953253615261326192316521632132106395216561749264916461529532536152617651425195419631923165216321321091766395426521656174926461525471546152617651425176419541963165216321532195403210917642652165639461747164615254715461526150617651502196706174716476517641 box27477_13_gram13_run0_eq (run_from_eq row27477Orientation.signs 32 2 0x2193916391529532536152613261923165216321321063952165617492649164615295325361526176514251954196319231652163213210917663954265216561749264 box27477_13_gram13_run32_eq (box27477_13_gram13_run64_eq))

def box27477_13_gram13 : Tree 12 := .close 66 0x219391639152953253615261326192316521632132106395216561749264916461529532536152617651425195419631923165216321321091766395426521656174926461525471546152617651425176419541963165216321532195403210917642652165639461747164615254715461526150617651502196706174716476517641
private theorem box27477_13_gram13_checked : box27477_13_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_13_gram13_run (by decide +kernel)

def box27477_13_gram1 : Tree 12 := .split 0 0x0 1 7 (-113504294565430) box27477_13_gram2 box27477_13_gram13
private theorem box27477_13_gram1_checked : box27477_13_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_13_gram1_run box27477_13_gram1_left_eq box27477_13_gram1_right_eq box27477_13_gram2_checked box27477_13_gram13_checked

private def box27477_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_13_gram0_right.bind (run row27477Orientation.signs 12 0x976096507640954076206094607270625061547096507640))).map Grid.toRows)
private def box27477_13_gram14_run0 : Option (Grid 12) := box27477_13_gram14_run0Rows.map Grid.ofRows
private theorem box27477_13_gram14_run0_eq : (box27477_13_gram0_right.bind (run row27477Orientation.signs 12 0x976096507640954076206094607270625061547096507640)) = box27477_13_gram14_run0 := by decide +kernel

private theorem box27477_13_gram14_run : box27477_13_gram0_right.bind (run row27477Orientation.signs 12 0x976096507640954076206094607270625061547096507640) = box27477_13_gram14_run0 :=
  box27477_13_gram14_run0_eq

def box27477_13_gram14 : Tree 12 := .close 12 0x976096507640954076206094607270625061547096507640
private theorem box27477_13_gram14_checked : box27477_13_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box27477_13_gram14_run (by decide +kernel)

def box27477_13_gram0 : Tree 12 := .split 30 0x609450619650609496505061954154734350546165216021216595737352635261526052526150616521502192306320321021656152652121509140 0 7 (98520570347827) box27477_13_gram1 box27477_13_gram14
private theorem box27477_13_gram0_checked : box27477_13_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_13_start = true :=
  Tree.checkToFrom_split_eq box27477_13_gram0_run box27477_13_gram0_left_eq box27477_13_gram0_right_eq box27477_13_gram1_checked box27477_13_gram14_checked

def box27477_13 : CoherenceTree 12 := .box box27477_13_gram0

theorem box27477_13_checked : box27477_13.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27477_13_gram0)
    box27477_13_start_eq box27477_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
