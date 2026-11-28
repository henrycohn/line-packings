module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29668 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29668_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29668Pattern row29668Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
private def box29668_7_start : Option (Grid 11) := box29668_7_startRows.map Grid.ofRows
private theorem box29668_7_start_eq : (some (angleStart row29668Pattern row29668Cuts (198946249656300, 199376114722296))) = box29668_7_start := by decide +kernel

private def box29668_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_start.bind (run row29668Orientation.signs 8 0x21532130321021532130321021532130321091402130321061949764715321539460))).map Grid.toRows)
private def box29668_7_gram0_run0 : Option (Grid 11) := box29668_7_gram0_run0Rows.map Grid.ofRows
private theorem box29668_7_gram0_run0_eq : (box29668_7_start.bind (run row29668Orientation.signs 8 0x21532130321021532130321021532130321091402130321061949764715321539460)) = box29668_7_gram0_run0 := by decide +kernel

private def box29668_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram0_run0.bind (run row29668Orientation.signs 8 0x215321303210215321303210215321303210))).map Grid.toRows)
private def box29668_7_gram0_run8 : Option (Grid 11) := box29668_7_gram0_run8Rows.map Grid.ofRows
private theorem box29668_7_gram0_run8_eq : (box29668_7_gram0_run0.bind (run row29668Orientation.signs 8 0x215321303210215321303210215321303210)) = box29668_7_gram0_run8 := by decide +kernel

private def box29668_7_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram0_run8.bind (run row29668Orientation.signs 1 0x2153))).map Grid.toRows)
private def box29668_7_gram0_run16 : Option (Grid 11) := box29668_7_gram0_run16Rows.map Grid.ofRows
private theorem box29668_7_gram0_run16_eq : (box29668_7_gram0_run8.bind (run row29668Orientation.signs 1 0x2153)) = box29668_7_gram0_run16 := by decide +kernel

private theorem box29668_7_gram0_run : box29668_7_start.bind (run row29668Orientation.signs 17 0x21532130321021532130321021532130321091402130321061949764715321539460) = box29668_7_gram0_run16 :=
  run_from_eq row29668Orientation.signs 8 9 0x21532130321021532130321021532130321091402130321061949764715321539460 box29668_7_gram0_run0_eq (run_from_eq row29668Orientation.signs 8 1 0x215321303210215321303210215321303210 box29668_7_gram0_run8_eq (box29668_7_gram0_run16_eq))

private def box29668_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram0_run16 0 0 0 7 (117496005565083) false).map Grid.toRows)
private def box29668_7_gram0_left : Option (Grid 11) := box29668_7_gram0_leftRows.map Grid.ofRows
private theorem box29668_7_gram0_left_eq : splitChild? row29668Orientation.signs box29668_7_gram0_run16 0 0 0 7 (117496005565083) false = box29668_7_gram0_left := by decide +kernel

private def box29668_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram0_run16 0 0 0 7 (117496005565083) true).map Grid.toRows)
private def box29668_7_gram0_right : Option (Grid 11) := box29668_7_gram0_rightRows.map Grid.ofRows
private theorem box29668_7_gram0_right_eq : splitChild? row29668Orientation.signs box29668_7_gram0_run16 0 0 0 7 (117496005565083) true = box29668_7_gram0_right := by decide +kernel

private def box29668_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram0_left.bind (run row29668Orientation.signs 8 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153546270626352605265709740954071302130762032104276507665746072706254719760764071302130762073203210))).map Grid.toRows)
private def box29668_7_gram1_run0 : Option (Grid 11) := box29668_7_gram1_run0Rows.map Grid.ofRows
private theorem box29668_7_gram1_run0_eq : (box29668_7_gram0_left.bind (run row29668Orientation.signs 8 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153546270626352605265709740954071302130762032104276507665746072706254719760764071302130762073203210)) = box29668_7_gram1_run0 := by decide +kernel

private def box29668_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run0.bind (run row29668Orientation.signs 8 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570946097409540713076209175657486937153617260725462706250628032827173519831657094607640954071302130762073203210427691755074865321535462706263526052657097409540713021307620321042765076657460727062))).map Grid.toRows)
private def box29668_7_gram1_run8 : Option (Grid 11) := box29668_7_gram1_run8Rows.map Grid.ofRows
private theorem box29668_7_gram1_run8_eq : (box29668_7_gram1_run0.bind (run row29668Orientation.signs 8 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570946097409540713076209175657486937153617260725462706250628032827173519831657094607640954071302130762073203210427691755074865321535462706263526052657097409540713021307620321042765076657460727062)) = box29668_7_gram1_run8 := by decide +kernel

private def box29668_7_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run8.bind (run row29668Orientation.signs 8 0x917297819871972198609740921071868076917581747164869363526152605284914091867198616190867065709460974095407130762091756574869371536172607254627062506280328271735198316570946076409540713021307620732032104276917550748653215354627062635260526570974095407130))).map Grid.toRows)
private def box29668_7_gram1_run16 : Option (Grid 11) := box29668_7_gram1_run16Rows.map Grid.ofRows
private theorem box29668_7_gram1_run16_eq : (box29668_7_gram1_run8.bind (run row29668Orientation.signs 8 0x917297819871972198609740921071868076917581747164869363526152605284914091867198616190867065709460974095407130762091756574869371536172607254627062506280328271735198316570946076409540713021307620732032104276917550748653215354627062635260526570974095407130)) = box29668_7_gram1_run16 := by decide +kernel

private def box29668_7_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run16.bind (run row29668Orientation.signs 8 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153))).map Grid.toRows)
private def box29668_7_gram1_run24 : Option (Grid 11) := box29668_7_gram1_run24Rows.map Grid.ofRows
private theorem box29668_7_gram1_run24_eq : (box29668_7_gram1_run16.bind (run row29668Orientation.signs 8 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153)) = box29668_7_gram1_run24 := by decide +kernel

private def box29668_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run24.bind (run row29668Orientation.signs 8 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570946097409540713076209175657486937153617260725462706250628032827173519831657094607640954071302130))).map Grid.toRows)
private def box29668_7_gram1_run32 : Option (Grid 11) := box29668_7_gram1_run32Rows.map Grid.ofRows
private theorem box29668_7_gram1_run32_eq : (box29668_7_gram1_run24.bind (run row29668Orientation.signs 8 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570946097409540713076209175657486937153617260725462706250628032827173519831657094607640954071302130)) = box29668_7_gram1_run32 := by decide +kernel

private def box29668_7_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run32.bind (run row29668Orientation.signs 8 0x917297819871972198609740921071868076917581747164869363526152605284914091867198616190867065709460974095407130762091756574869371536172607254627062506280328271))).map Grid.toRows)
private def box29668_7_gram1_run40 : Option (Grid 11) := box29668_7_gram1_run40Rows.map Grid.ofRows
private theorem box29668_7_gram1_run40_eq : (box29668_7_gram1_run32.bind (run row29668Orientation.signs 8 0x917297819871972198609740921071868076917581747164869363526152605284914091867198616190867065709460974095407130762091756574869371536172607254627062506280328271)) = box29668_7_gram1_run40 := by decide +kernel

private def box29668_7_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run40.bind (run row29668Orientation.signs 8 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693))).map Grid.toRows)
private def box29668_7_gram1_run48 : Option (Grid 11) := box29668_7_gram1_run48Rows.map Grid.ofRows
private theorem box29668_7_gram1_run48_eq : (box29668_7_gram1_run40.bind (run row29668Orientation.signs 8 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693)) = box29668_7_gram1_run48 := by decide +kernel

private def box29668_7_gram1_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run48.bind (run row29668Orientation.signs 8 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570))).map Grid.toRows)
private def box29668_7_gram1_run56 : Option (Grid 11) := box29668_7_gram1_run56Rows.map Grid.ofRows
private theorem box29668_7_gram1_run56_eq : (box29668_7_gram1_run48.bind (run row29668Orientation.signs 8 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570)) = box29668_7_gram1_run56 := by decide +kernel

private def box29668_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run56.bind (run row29668Orientation.signs 8 0x917297819871972198609740921071868076917581747164869363526152))).map Grid.toRows)
private def box29668_7_gram1_run64 : Option (Grid 11) := box29668_7_gram1_run64Rows.map Grid.ofRows
private theorem box29668_7_gram1_run64_eq : (box29668_7_gram1_run56.bind (run row29668Orientation.signs 8 0x917297819871972198609740921071868076917581747164869363526152)) = box29668_7_gram1_run64 := by decide +kernel

private def box29668_7_gram1_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram1_run64.bind (run row29668Orientation.signs 7 0x9172978198719721986097409210))).map Grid.toRows)
private def box29668_7_gram1_run72 : Option (Grid 11) := box29668_7_gram1_run72Rows.map Grid.ofRows
private theorem box29668_7_gram1_run72_eq : (box29668_7_gram1_run64.bind (run row29668Orientation.signs 7 0x9172978198719721986097409210)) = box29668_7_gram1_run72 := by decide +kernel

private theorem box29668_7_gram1_run : box29668_7_gram0_left.bind (run row29668Orientation.signs 79 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153546270626352605265709740954071302130762032104276507665746072706254719760764071302130762073203210) = box29668_7_gram1_run72 :=
  run_from_eq row29668Orientation.signs 8 71 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153546270626352605265709740954071302130762032104276507665746072706254719760764071302130762073203210 box29668_7_gram1_run0_eq (run_from_eq row29668Orientation.signs 8 63 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570946097409540713076209175657486937153617260725462706250628032827173519831657094607640954071302130762073203210427691755074865321535462706263526052657097409540713021307620321042765076657460727062 box29668_7_gram1_run8_eq (run_from_eq row29668Orientation.signs 8 55 0x917297819871972198609740921071868076917581747164869363526152605284914091867198616190867065709460974095407130762091756574869371536172607254627062506280328271735198316570946076409540713021307620732032104276917550748653215354627062635260526570974095407130 box29668_7_gram1_run16_eq (run_from_eq row29668Orientation.signs 8 47 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153 box29668_7_gram1_run24_eq (run_from_eq row29668Orientation.signs 8 39 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570946097409540713076209175657486937153617260725462706250628032827173519831657094607640954071302130 box29668_7_gram1_run32_eq (run_from_eq row29668Orientation.signs 8 31 0x917297819871972198609740921071868076917581747164869363526152605284914091867198616190867065709460974095407130762091756574869371536172607254627062506280328271 box29668_7_gram1_run40_eq (run_from_eq row29668Orientation.signs 8 23 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693 box29668_7_gram1_run48_eq (run_from_eq row29668Orientation.signs 8 15 0x91729781987197219860974092107186807691758174716486936352615260528491409186719861619086706570 box29668_7_gram1_run56_eq (run_from_eq row29668Orientation.signs 8 7 0x917297819871972198609740921071868076917581747164869363526152 box29668_7_gram1_run64_eq (box29668_7_gram1_run72_eq)))))))))

def box29668_7_gram1 : Tree 11 := .close 79 0x9172978198719721986097409210718680769175817471648693635261526052849140918671986161908670657094609740954071307620917565748693715361726072546270625062803282717351983165709460764095407130213076207320321042769175507486532153546270626352605265709740954071302130762032104276507665746072706254719760764071302130762073203210
private theorem box29668_7_gram1_checked : box29668_7_gram1.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box29668_7_gram1_run (by decide +kernel)

private def box29668_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram0_right.bind (run row29668Orientation.signs 8 0x502121303210215321303210215321303210))).map Grid.toRows)
private def box29668_7_gram2_run0 : Option (Grid 11) := box29668_7_gram2_run0Rows.map Grid.ofRows
private theorem box29668_7_gram2_run0_eq : (box29668_7_gram0_right.bind (run row29668Orientation.signs 8 0x502121303210215321303210215321303210)) = box29668_7_gram2_run0 := by decide +kernel

private def box29668_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram2_run0.bind (run row29668Orientation.signs 1 0x5021))).map Grid.toRows)
private def box29668_7_gram2_run8 : Option (Grid 11) := box29668_7_gram2_run8Rows.map Grid.ofRows
private theorem box29668_7_gram2_run8_eq : (box29668_7_gram2_run0.bind (run row29668Orientation.signs 1 0x5021)) = box29668_7_gram2_run8 := by decide +kernel

private theorem box29668_7_gram2_run : box29668_7_gram0_right.bind (run row29668Orientation.signs 9 0x502121303210215321303210215321303210) = box29668_7_gram2_run8 :=
  run_from_eq row29668Orientation.signs 8 1 0x502121303210215321303210215321303210 box29668_7_gram2_run0_eq (box29668_7_gram2_run8_eq)

private def box29668_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram2_run8 0 0 1 7 (-67982806214957) false).map Grid.toRows)
private def box29668_7_gram2_left : Option (Grid 11) := box29668_7_gram2_leftRows.map Grid.ofRows
private theorem box29668_7_gram2_left_eq : splitChild? row29668Orientation.signs box29668_7_gram2_run8 0 0 1 7 (-67982806214957) false = box29668_7_gram2_left := by decide +kernel

private def box29668_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram2_run8 0 0 1 7 (-67982806214957) true).map Grid.toRows)
private def box29668_7_gram2_right : Option (Grid 11) := box29668_7_gram2_rightRows.map Grid.ofRows
private theorem box29668_7_gram2_right_eq : splitChild? row29668Orientation.signs box29668_7_gram2_run8 0 0 1 7 (-67982806214957) true = box29668_7_gram2_right := by decide +kernel

private def box29668_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram2_left.bind (run row29668Orientation.signs 8 0x9781974191609840917571949754915484715471954061749783715375325471735197417621))).map Grid.toRows)
private def box29668_7_gram3_run0 : Option (Grid 11) := box29668_7_gram3_run0Rows.map Grid.ofRows
private theorem box29668_7_gram3_run0_eq : (box29668_7_gram2_left.bind (run row29668Orientation.signs 8 0x9781974191609840917571949754915484715471954061749783715375325471735197417621)) = box29668_7_gram3_run0 := by decide +kernel

private def box29668_7_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram3_run0.bind (run row29668Orientation.signs 8 0x97819741916098409175719497549154847154719540))).map Grid.toRows)
private def box29668_7_gram3_run8 : Option (Grid 11) := box29668_7_gram3_run8Rows.map Grid.ofRows
private theorem box29668_7_gram3_run8_eq : (box29668_7_gram3_run0.bind (run row29668Orientation.signs 8 0x97819741916098409175719497549154847154719540)) = box29668_7_gram3_run8 := by decide +kernel

private def box29668_7_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram3_run8.bind (run row29668Orientation.signs 3 0x978197419160))).map Grid.toRows)
private def box29668_7_gram3_run16 : Option (Grid 11) := box29668_7_gram3_run16Rows.map Grid.ofRows
private theorem box29668_7_gram3_run16_eq : (box29668_7_gram3_run8.bind (run row29668Orientation.signs 3 0x978197419160)) = box29668_7_gram3_run16 := by decide +kernel

private theorem box29668_7_gram3_run : box29668_7_gram2_left.bind (run row29668Orientation.signs 19 0x9781974191609840917571949754915484715471954061749783715375325471735197417621) = box29668_7_gram3_run16 :=
  run_from_eq row29668Orientation.signs 8 11 0x9781974191609840917571949754915484715471954061749783715375325471735197417621 box29668_7_gram3_run0_eq (run_from_eq row29668Orientation.signs 8 3 0x97819741916098409175719497549154847154719540 box29668_7_gram3_run8_eq (box29668_7_gram3_run16_eq))

def box29668_7_gram3 : Tree 11 := .close 19 0x9781974191609840917571949754915484715471954061749783715375325471735197417621
private theorem box29668_7_gram3_checked : box29668_7_gram3.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box29668_7_gram3_run (by decide +kernel)

private def box29668_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram2_right.bind (run row29668Orientation.signs 2 0xa1858571))).map Grid.toRows)
private def box29668_7_gram4_run0 : Option (Grid 11) := box29668_7_gram4_run0Rows.map Grid.ofRows
private theorem box29668_7_gram4_run0_eq : (box29668_7_gram2_right.bind (run row29668Orientation.signs 2 0xa1858571)) = box29668_7_gram4_run0 := by decide +kernel

private theorem box29668_7_gram4_run : box29668_7_gram2_right.bind (run row29668Orientation.signs 2 0xa1858571) = box29668_7_gram4_run0 :=
  box29668_7_gram4_run0_eq

private def box29668_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram4_run0 0 0 0 7 (158436060143689) false).map Grid.toRows)
private def box29668_7_gram4_left : Option (Grid 11) := box29668_7_gram4_leftRows.map Grid.ofRows
private theorem box29668_7_gram4_left_eq : splitChild? row29668Orientation.signs box29668_7_gram4_run0 0 0 0 7 (158436060143689) false = box29668_7_gram4_left := by decide +kernel

private def box29668_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram4_run0 0 0 0 7 (158436060143689) true).map Grid.toRows)
private def box29668_7_gram4_right : Option (Grid 11) := box29668_7_gram4_rightRows.map Grid.ofRows
private theorem box29668_7_gram4_right_eq : splitChild? row29668Orientation.signs box29668_7_gram4_run0 0 0 0 7 (158436060143689) true = box29668_7_gram4_right := by decide +kernel

private theorem box29668_7_gram5_run : box29668_7_gram4_left.bind (run row29668Orientation.signs 0 0x0) = box29668_7_gram4_left :=
  run_from_zero row29668Orientation.signs 0 box29668_7_gram4_left

private def box29668_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram4_left 0 0 1 7 (-33868937497114) false).map Grid.toRows)
private def box29668_7_gram5_left : Option (Grid 11) := box29668_7_gram5_leftRows.map Grid.ofRows
private theorem box29668_7_gram5_left_eq : splitChild? row29668Orientation.signs box29668_7_gram4_left 0 0 1 7 (-33868937497114) false = box29668_7_gram5_left := by decide +kernel

private def box29668_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram4_left 0 0 1 7 (-33868937497114) true).map Grid.toRows)
private def box29668_7_gram5_right : Option (Grid 11) := box29668_7_gram5_rightRows.map Grid.ofRows
private theorem box29668_7_gram5_right_eq : splitChild? row29668Orientation.signs box29668_7_gram4_left 0 0 1 7 (-33868937497114) true = box29668_7_gram5_right := by decide +kernel

private def box29668_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram5_left.bind (run row29668Orientation.signs 8 0x917497819841974197a59154a781954084715471))).map Grid.toRows)
private def box29668_7_gram6_run0 : Option (Grid 11) := box29668_7_gram6_run0Rows.map Grid.ofRows
private theorem box29668_7_gram6_run0_eq : (box29668_7_gram5_left.bind (run row29668Orientation.signs 8 0x917497819841974197a59154a781954084715471)) = box29668_7_gram6_run0 := by decide +kernel

private def box29668_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram6_run0.bind (run row29668Orientation.signs 2 0x91749781))).map Grid.toRows)
private def box29668_7_gram6_run8 : Option (Grid 11) := box29668_7_gram6_run8Rows.map Grid.ofRows
private theorem box29668_7_gram6_run8_eq : (box29668_7_gram6_run0.bind (run row29668Orientation.signs 2 0x91749781)) = box29668_7_gram6_run8 := by decide +kernel

private theorem box29668_7_gram6_run : box29668_7_gram5_left.bind (run row29668Orientation.signs 10 0x917497819841974197a59154a781954084715471) = box29668_7_gram6_run8 :=
  run_from_eq row29668Orientation.signs 8 2 0x917497819841974197a59154a781954084715471 box29668_7_gram6_run0_eq (box29668_7_gram6_run8_eq)

def box29668_7_gram6 : Tree 11 := .close 10 0x917497819841974197a59154a781954084715471
private theorem box29668_7_gram6_checked : box29668_7_gram6.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box29668_7_gram6_run (by decide +kernel)

private def box29668_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram5_right.bind (run row29668Orientation.signs 8 0x72102153537173513251705150212170731070517321))).map Grid.toRows)
private def box29668_7_gram7_run0 : Option (Grid 11) := box29668_7_gram7_run0Rows.map Grid.ofRows
private theorem box29668_7_gram7_run0_eq : (box29668_7_gram5_right.bind (run row29668Orientation.signs 8 0x72102153537173513251705150212170731070517321)) = box29668_7_gram7_run0 := by decide +kernel

private def box29668_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram7_run0.bind (run row29668Orientation.signs 3 0x721021535371))).map Grid.toRows)
private def box29668_7_gram7_run8 : Option (Grid 11) := box29668_7_gram7_run8Rows.map Grid.ofRows
private theorem box29668_7_gram7_run8_eq : (box29668_7_gram7_run0.bind (run row29668Orientation.signs 3 0x721021535371)) = box29668_7_gram7_run8 := by decide +kernel

private theorem box29668_7_gram7_run : box29668_7_gram5_right.bind (run row29668Orientation.signs 11 0x72102153537173513251705150212170731070517321) = box29668_7_gram7_run8 :=
  run_from_eq row29668Orientation.signs 8 3 0x72102153537173513251705150212170731070517321 box29668_7_gram7_run0_eq (box29668_7_gram7_run8_eq)

def box29668_7_gram7 : Tree 11 := .close 11 0x72102153537173513251705150212170731070517321
private theorem box29668_7_gram7_checked : box29668_7_gram7.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box29668_7_gram7_run (by decide +kernel)

def box29668_7_gram5 : Tree 11 := .split 0 0x0 1 7 (-33868937497114) box29668_7_gram6 box29668_7_gram7
private theorem box29668_7_gram5_checked : box29668_7_gram5.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box29668_7_gram5_run box29668_7_gram5_left_eq box29668_7_gram5_right_eq box29668_7_gram6_checked box29668_7_gram7_checked

private def box29668_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram4_right.bind (run row29668Orientation.signs 1 0x7320))).map Grid.toRows)
private def box29668_7_gram8_run0 : Option (Grid 11) := box29668_7_gram8_run0Rows.map Grid.ofRows
private theorem box29668_7_gram8_run0_eq : (box29668_7_gram4_right.bind (run row29668Orientation.signs 1 0x7320)) = box29668_7_gram8_run0 := by decide +kernel

private theorem box29668_7_gram8_run : box29668_7_gram4_right.bind (run row29668Orientation.signs 1 0x7320) = box29668_7_gram8_run0 :=
  box29668_7_gram8_run0_eq

private def box29668_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram8_run0 0 0 1 7 (-33868937497114) false).map Grid.toRows)
private def box29668_7_gram8_left : Option (Grid 11) := box29668_7_gram8_leftRows.map Grid.ofRows
private theorem box29668_7_gram8_left_eq : splitChild? row29668Orientation.signs box29668_7_gram8_run0 0 0 1 7 (-33868937497114) false = box29668_7_gram8_left := by decide +kernel

private def box29668_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_7_gram8_run0 0 0 1 7 (-33868937497114) true).map Grid.toRows)
private def box29668_7_gram8_right : Option (Grid 11) := box29668_7_gram8_rightRows.map Grid.ofRows
private theorem box29668_7_gram8_right_eq : splitChild? row29668Orientation.signs box29668_7_gram8_run0 0 0 1 7 (-33868937497114) true = box29668_7_gram8_right := by decide +kernel

private def box29668_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram8_left.bind (run row29668Orientation.signs 8 0x9174978198419741915497839840954084715471))).map Grid.toRows)
private def box29668_7_gram9_run0 : Option (Grid 11) := box29668_7_gram9_run0Rows.map Grid.ofRows
private theorem box29668_7_gram9_run0_eq : (box29668_7_gram8_left.bind (run row29668Orientation.signs 8 0x9174978198419741915497839840954084715471)) = box29668_7_gram9_run0 := by decide +kernel

private def box29668_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram9_run0.bind (run row29668Orientation.signs 2 0x91749781))).map Grid.toRows)
private def box29668_7_gram9_run8 : Option (Grid 11) := box29668_7_gram9_run8Rows.map Grid.ofRows
private theorem box29668_7_gram9_run8_eq : (box29668_7_gram9_run0.bind (run row29668Orientation.signs 2 0x91749781)) = box29668_7_gram9_run8 := by decide +kernel

private theorem box29668_7_gram9_run : box29668_7_gram8_left.bind (run row29668Orientation.signs 10 0x9174978198419741915497839840954084715471) = box29668_7_gram9_run8 :=
  run_from_eq row29668Orientation.signs 8 2 0x9174978198419741915497839840954084715471 box29668_7_gram9_run0_eq (box29668_7_gram9_run8_eq)

def box29668_7_gram9 : Tree 11 := .close 10 0x9174978198419741915497839840954084715471
private theorem box29668_7_gram9_checked : box29668_7_gram9.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box29668_7_gram9_run (by decide +kernel)

private def box29668_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram8_right.bind (run row29668Orientation.signs 8 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a1759175a78197419540a175a78154718271))).map Grid.toRows)
private def box29668_7_gram10_run0 : Option (Grid 11) := box29668_7_gram10_run0Rows.map Grid.ofRows
private theorem box29668_7_gram10_run0_eq : (box29668_7_gram8_right.bind (run row29668Orientation.signs 8 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a1759175a78197419540a175a78154718271)) = box29668_7_gram10_run0 := by decide +kernel

private def box29668_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram10_run0.bind (run row29668Orientation.signs 8 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a175))).map Grid.toRows)
private def box29668_7_gram10_run8 : Option (Grid 11) := box29668_7_gram10_run8Rows.map Grid.ofRows
private theorem box29668_7_gram10_run8_eq : (box29668_7_gram10_run0.bind (run row29668Orientation.signs 8 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a175)) = box29668_7_gram10_run8 := by decide +kernel

private def box29668_7_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram10_run8.bind (run row29668Orientation.signs 8 0x5490946040a995a7a09797a5a475a493a352))).map Grid.toRows)
private def box29668_7_gram10_run16 : Option (Grid 11) := box29668_7_gram10_run16Rows.map Grid.ofRows
private theorem box29668_7_gram10_run16_eq : (box29668_7_gram10_run8.bind (run row29668Orientation.signs 8 0x5490946040a995a7a09797a5a475a493a352)) = box29668_7_gram10_run16 := by decide +kernel

private def box29668_7_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_7_gram10_run16.bind (run row29668Orientation.signs 1 0x5490))).map Grid.toRows)
private def box29668_7_gram10_run24 : Option (Grid 11) := box29668_7_gram10_run24Rows.map Grid.ofRows
private theorem box29668_7_gram10_run24_eq : (box29668_7_gram10_run16.bind (run row29668Orientation.signs 1 0x5490)) = box29668_7_gram10_run24 := by decide +kernel

private theorem box29668_7_gram10_run : box29668_7_gram8_right.bind (run row29668Orientation.signs 25 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a1759175a78197419540a175a78154718271) = box29668_7_gram10_run24 :=
  run_from_eq row29668Orientation.signs 8 17 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a1759175a78197419540a175a78154718271 box29668_7_gram10_run0_eq (run_from_eq row29668Orientation.signs 8 9 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a175 box29668_7_gram10_run8_eq (run_from_eq row29668Orientation.signs 8 1 0x5490946040a995a7a09797a5a475a493a352 box29668_7_gram10_run16_eq (box29668_7_gram10_run24_eq)))

def box29668_7_gram10 : Tree 11 := .close 25 0x5490946040a995a7a09797a5a475a493a352a0524391a781a281974191a797a5a1759175a78197419540a175a78154718271
private theorem box29668_7_gram10_checked : box29668_7_gram10.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box29668_7_gram10_run (by decide +kernel)

def box29668_7_gram8 : Tree 11 := .split 1 0x7320 1 7 (-33868937497114) box29668_7_gram9 box29668_7_gram10
private theorem box29668_7_gram8_checked : box29668_7_gram8.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box29668_7_gram8_run box29668_7_gram8_left_eq box29668_7_gram8_right_eq box29668_7_gram9_checked box29668_7_gram10_checked

def box29668_7_gram4 : Tree 11 := .split 2 0xa1858571 0 7 (158436060143689) box29668_7_gram5 box29668_7_gram8
private theorem box29668_7_gram4_checked : box29668_7_gram4.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box29668_7_gram4_run box29668_7_gram4_left_eq box29668_7_gram4_right_eq box29668_7_gram5_checked box29668_7_gram8_checked

def box29668_7_gram2 : Tree 11 := .split 9 0x502121303210215321303210215321303210 1 7 (-67982806214957) box29668_7_gram3 box29668_7_gram4
private theorem box29668_7_gram2_checked : box29668_7_gram2.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box29668_7_gram2_run box29668_7_gram2_left_eq box29668_7_gram2_right_eq box29668_7_gram3_checked box29668_7_gram4_checked

def box29668_7_gram0 : Tree 11 := .split 17 0x21532130321021532130321021532130321091402130321061949764715321539460 0 7 (117496005565083) box29668_7_gram1 box29668_7_gram2
private theorem box29668_7_gram0_checked : box29668_7_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_7_start = true :=
  Tree.checkToFrom_split_eq box29668_7_gram0_run box29668_7_gram0_left_eq box29668_7_gram0_right_eq box29668_7_gram1_checked box29668_7_gram2_checked

def box29668_7 : CoherenceTree 11 := .box box29668_7_gram0

theorem box29668_7_checked : box29668_7.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29668Pattern) (s := row29668Orientation.signs) (cuts := row29668Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box29668_7_gram0)
    box29668_7_start_eq box29668_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
