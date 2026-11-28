module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.Bounds

/-! # Gram checks for row 23068 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram0_left.bind (run row23068Orientation.signs 8 0x70325021213042103210215321303210))).map Grid.toRows)
private def box23068_0_gram1_run0 : Option (Grid 12) := box23068_0_gram1_run0Rows.map Grid.ofRows
private theorem box23068_0_gram1_run0_eq : (box23068_0_gram0_left.bind (run row23068Orientation.signs 8 0x70325021213042103210215321303210)) = box23068_0_gram1_run0 := by decide +kernel

private theorem box23068_0_gram1_run : box23068_0_gram0_left.bind (run row23068Orientation.signs 8 0x70325021213042103210215321303210) = box23068_0_gram1_run0 :=
  box23068_0_gram1_run0_eq

private def box23068_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram1_run0 0 0 0 5 (160921300645635) false).map Grid.toRows)
private def box23068_0_gram1_left : Option (Grid 12) := box23068_0_gram1_leftRows.map Grid.ofRows
private theorem box23068_0_gram1_left_eq : splitChild? row23068Orientation.signs box23068_0_gram1_run0 0 0 0 5 (160921300645635) false = box23068_0_gram1_left := by decide +kernel

private def box23068_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram1_run0 0 0 0 5 (160921300645635) true).map Grid.toRows)
private def box23068_0_gram1_right : Option (Grid 12) := box23068_0_gram1_rightRows.map Grid.ofRows
private theorem box23068_0_gram1_right_eq : splitChild? row23068Orientation.signs box23068_0_gram1_run0 0 0 0 5 (160921300645635) true = box23068_0_gram1_right := by decide +kernel

private def box23068_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram1_left.bind (run row23068Orientation.signs 32 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b0514051423143215021439054707460215076406540213053205310431032104297719470949173605275327132703240519231423150216490746054602150764065409530213053205310321091736152605271327032405150216490657074605460215021303210605270325021657021502130321050212150))).map Grid.toRows)
private def box23068_0_gram2_run0 : Option (Grid 12) := box23068_0_gram2_run0Rows.map Grid.ofRows
private theorem box23068_0_gram2_run0_eq : (box23068_0_gram1_left.bind (run row23068Orientation.signs 32 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b0514051423143215021439054707460215076406540213053205310431032104297719470949173605275327132703240519231423150216490746054602150764065409530213053205310321091736152605271327032405150216490657074605460215021303210605270325021657021502130321050212150)) = box23068_0_gram2_run0 := by decide +kernel

private def box23068_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram2_run0.bind (run row23068Orientation.signs 32 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b05140514231432150214390547074602150764065402130532053104310321042977194709491736052753271327032405192314231502164907460))).map Grid.toRows)
private def box23068_0_gram2_run32 : Option (Grid 12) := box23068_0_gram2_run32Rows.map Grid.ofRows
private theorem box23068_0_gram2_run32_eq : (box23068_0_gram2_run0.bind (run row23068Orientation.signs 32 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b05140514231432150214390547074602150764065402130532053104310321042977194709491736052753271327032405192314231502164907460)) = box23068_0_gram2_run32 := by decide +kernel

private def box23068_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram2_run32.bind (run row23068Orientation.signs 32 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a184547342739143605275327432))).map Grid.toRows)
private def box23068_0_gram2_run64 : Option (Grid 12) := box23068_0_gram2_run64Rows.map Grid.ofRows
private theorem box23068_0_gram2_run64_eq : (box23068_0_gram2_run32.bind (run row23068Orientation.signs 32 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a184547342739143605275327432)) = box23068_0_gram2_run64 := by decide +kernel

private def box23068_0_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram2_run64.bind (run row23068Orientation.signs 4 0xb7a1ba81ba71b761))).map Grid.toRows)
private def box23068_0_gram2_run96 : Option (Grid 12) := box23068_0_gram2_run96Rows.map Grid.ofRows
private theorem box23068_0_gram2_run96_eq : (box23068_0_gram2_run64.bind (run row23068Orientation.signs 4 0xb7a1ba81ba71b761)) = box23068_0_gram2_run96 := by decide +kernel

private theorem box23068_0_gram2_run : box23068_0_gram1_left.bind (run row23068Orientation.signs 100 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b0514051423143215021439054707460215076406540213053205310431032104297719470949173605275327132703240519231423150216490746054602150764065409530213053205310321091736152605271327032405150216490657074605460215021303210605270325021657021502130321050212150) = box23068_0_gram2_run96 :=
  run_from_eq row23068Orientation.signs 32 68 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b0514051423143215021439054707460215076406540213053205310431032104297719470949173605275327132703240519231423150216490746054602150764065409530213053205310321091736152605271327032405150216490657074605460215021303210605270325021657021502130321050212150 box23068_0_gram2_run0_eq (run_from_eq row23068Orientation.signs 32 36 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b05140514231432150214390547074602150764065402130532053104310321042977194709491736052753271327032405192314231502164907460 box23068_0_gram2_run32_eq (run_from_eq row23068Orientation.signs 32 4 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a184547342739143605275327432 box23068_0_gram2_run64_eq (box23068_0_gram2_run96_eq)))

def box23068_0_gram2 : Tree 12 := .close 100 0xb7a1ba81ba71b761b751762121303210b7967194a174619363526142713273216590749064909570b96021509540213053205310321071947094a18454734273914360527532743270324371b0514051423143215021439054707460215076406540213053205310431032104297719470949173605275327132703240519231423150216490746054602150764065409530213053205310321091736152605271327032405150216490657074605460215021303210605270325021657021502130321050212150
private theorem box23068_0_gram2_checked : box23068_0_gram2.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram2_run (by decide +kernel)

private def box23068_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram1_right.bind (run row23068Orientation.signs 22 0x7460213032102153703276902130321070947460213021537032769032107094215374602130321021535310))).map Grid.toRows)
private def box23068_0_gram3_run0 : Option (Grid 12) := box23068_0_gram3_run0Rows.map Grid.ofRows
private theorem box23068_0_gram3_run0_eq : (box23068_0_gram1_right.bind (run row23068Orientation.signs 22 0x7460213032102153703276902130321070947460213021537032769032107094215374602130321021535310)) = box23068_0_gram3_run0 := by decide +kernel

private theorem box23068_0_gram3_run : box23068_0_gram1_right.bind (run row23068Orientation.signs 22 0x7460213032102153703276902130321070947460213021537032769032107094215374602130321021535310) = box23068_0_gram3_run0 :=
  box23068_0_gram3_run0_eq

private def box23068_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram3_run0 0 0 1 11 (45855245976825) false).map Grid.toRows)
private def box23068_0_gram3_left : Option (Grid 12) := box23068_0_gram3_leftRows.map Grid.ofRows
private theorem box23068_0_gram3_left_eq : splitChild? row23068Orientation.signs box23068_0_gram3_run0 0 0 1 11 (45855245976825) false = box23068_0_gram3_left := by decide +kernel

private def box23068_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram3_run0 0 0 1 11 (45855245976825) true).map Grid.toRows)
private def box23068_0_gram3_right : Option (Grid 12) := box23068_0_gram3_rightRows.map Grid.ofRows
private theorem box23068_0_gram3_right_eq : splitChild? row23068Orientation.signs box23068_0_gram3_run0 0 0 1 11 (45855245976825) true = box23068_0_gram3_right := by decide +kernel

private def box23068_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram3_left.bind (run row23068Orientation.signs 12 0xb796719491b0b96054b1b941b460b052b251b05121303210))).map Grid.toRows)
private def box23068_0_gram4_run0 : Option (Grid 12) := box23068_0_gram4_run0Rows.map Grid.ofRows
private theorem box23068_0_gram4_run0_eq : (box23068_0_gram3_left.bind (run row23068Orientation.signs 12 0xb796719491b0b96054b1b941b460b052b251b05121303210)) = box23068_0_gram4_run0 := by decide +kernel

private theorem box23068_0_gram4_run : box23068_0_gram3_left.bind (run row23068Orientation.signs 12 0xb796719491b0b96054b1b941b460b052b251b05121303210) = box23068_0_gram4_run0 :=
  box23068_0_gram4_run0_eq

private def box23068_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram4_run0 0 0 0 5 (182539309845540) false).map Grid.toRows)
private def box23068_0_gram4_left : Option (Grid 12) := box23068_0_gram4_leftRows.map Grid.ofRows
private theorem box23068_0_gram4_left_eq : splitChild? row23068Orientation.signs box23068_0_gram4_run0 0 0 0 5 (182539309845540) false = box23068_0_gram4_left := by decide +kernel

private def box23068_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram4_run0 0 0 0 5 (182539309845540) true).map Grid.toRows)
private def box23068_0_gram4_right : Option (Grid 12) := box23068_0_gram4_rightRows.map Grid.ofRows
private theorem box23068_0_gram4_right_eq : splitChild? row23068Orientation.signs box23068_0_gram4_run0 0 0 0 5 (182539309845540) true = box23068_0_gram4_right := by decide +kernel

private def box23068_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram4_left.bind (run row23068Orientation.signs 32 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451213032107194753271327451b251a5412130321071942153b052753271326570b4607460764021303210215391b064904390213032107094b051405121505310))).map Grid.toRows)
private def box23068_0_gram5_run0 : Option (Grid 12) := box23068_0_gram5_run0Rows.map Grid.ofRows
private theorem box23068_0_gram5_run0_eq : (box23068_0_gram4_left.bind (run row23068Orientation.signs 32 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451213032107194753271327451b251a5412130321071942153b052753271326570b4607460764021303210215391b064904390213032107094b051405121505310)) = box23068_0_gram5_run0 := by decide +kernel

private def box23068_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram5_run0.bind (run row23068Orientation.signs 25 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451))).map Grid.toRows)
private def box23068_0_gram5_run32 : Option (Grid 12) := box23068_0_gram5_run32Rows.map Grid.ofRows
private theorem box23068_0_gram5_run32_eq : (box23068_0_gram5_run0.bind (run row23068Orientation.signs 25 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451)) = box23068_0_gram5_run32 := by decide +kernel

private theorem box23068_0_gram5_run : box23068_0_gram4_left.bind (run row23068Orientation.signs 57 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451213032107194753271327451b251a5412130321071942153b052753271326570b4607460764021303210215391b064904390213032107094b051405121505310) = box23068_0_gram5_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451213032107194753271327451b251a5412130321071942153b052753271326570b4607460764021303210215391b064904390213032107094b051405121505310 box23068_0_gram5_run0_eq (box23068_0_gram5_run32_eq)

private def box23068_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram5_run32 0 0 1 11 (29732562025367) false).map Grid.toRows)
private def box23068_0_gram5_left : Option (Grid 12) := box23068_0_gram5_leftRows.map Grid.ofRows
private theorem box23068_0_gram5_left_eq : splitChild? row23068Orientation.signs box23068_0_gram5_run32 0 0 1 11 (29732562025367) false = box23068_0_gram5_left := by decide +kernel

private def box23068_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram5_run32 0 0 1 11 (29732562025367) true).map Grid.toRows)
private def box23068_0_gram5_right : Option (Grid 12) := box23068_0_gram5_rightRows.map Grid.ofRows
private theorem box23068_0_gram5_right_eq : splitChild? row23068Orientation.signs box23068_0_gram5_run32 0 0 1 11 (29732562025367) true = box23068_0_gram5_right := by decide +kernel

private def box23068_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram5_left.bind (run row23068Orientation.signs 32 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81b981b761846143519541432191b061b0b960b460a3b8429798b692b6b075a184b762b35286b185b184b154b1b371b751b4517451b251b051ba419231423191b0))).map Grid.toRows)
private def box23068_0_gram6_run0 : Option (Grid 12) := box23068_0_gram6_run0Rows.map Grid.ofRows
private theorem box23068_0_gram6_run0_eq : (box23068_0_gram5_left.bind (run row23068Orientation.signs 32 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81b981b761846143519541432191b061b0b960b460a3b8429798b692b6b075a184b762b35286b185b184b154b1b371b751b4517451b251b051ba419231423191b0)) = box23068_0_gram6_run0 := by decide +kernel

private def box23068_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram6_run0.bind (run row23068Orientation.signs 18 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81))).map Grid.toRows)
private def box23068_0_gram6_run32 : Option (Grid 12) := box23068_0_gram6_run32Rows.map Grid.ofRows
private theorem box23068_0_gram6_run32_eq : (box23068_0_gram6_run0.bind (run row23068Orientation.signs 18 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81)) = box23068_0_gram6_run32 := by decide +kernel

private theorem box23068_0_gram6_run : box23068_0_gram5_left.bind (run row23068Orientation.signs 50 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81b981b761846143519541432191b061b0b960b460a3b8429798b692b6b075a184b762b35286b185b184b154b1b371b751b4517451b251b051ba419231423191b0) = box23068_0_gram6_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81b981b761846143519541432191b061b0b960b460a3b8429798b692b6b075a184b762b35286b185b184b154b1b371b751b4517451b251b051ba419231423191b0 box23068_0_gram6_run0_eq (box23068_0_gram6_run32_eq)

def box23068_0_gram6 : Tree 12 := .close 50 0xa197a987a187a975a5b487a4a194a97484939583a5737432a9b198b187b154b1b791ba81b981b761846143519541432191b061b0b960b460a3b8429798b692b6b075a184b762b35286b185b184b154b1b371b751b4517451b251b051ba419231423191b0
private theorem box23068_0_gram6_checked : box23068_0_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram6_run (by decide +kernel)

private def box23068_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram5_right.bind (run row23068Orientation.signs 21 0x81a4a173846161b0a3b8b3757194619363727532713286b1ba71b371b7517451b05161b0764021303210))).map Grid.toRows)
private def box23068_0_gram7_run0 : Option (Grid 12) := box23068_0_gram7_run0Rows.map Grid.ofRows
private theorem box23068_0_gram7_run0_eq : (box23068_0_gram5_right.bind (run row23068Orientation.signs 21 0x81a4a173846161b0a3b8b3757194619363727532713286b1ba71b371b7517451b05161b0764021303210)) = box23068_0_gram7_run0 := by decide +kernel

private theorem box23068_0_gram7_run : box23068_0_gram5_right.bind (run row23068Orientation.signs 21 0x81a4a173846161b0a3b8b3757194619363727532713286b1ba71b371b7517451b05161b0764021303210) = box23068_0_gram7_run0 :=
  box23068_0_gram7_run0_eq

def box23068_0_gram7 : Tree 12 := .close 21 0x81a4a173846161b0a3b8b3757194619363727532713286b1ba71b371b7517451b05161b0764021303210
private theorem box23068_0_gram7_checked : box23068_0_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram7_run (by decide +kernel)

def box23068_0_gram5 : Tree 12 := .split 57 0x71947094a184619321536372b762753271327032745176408430213032107194709421536152b05275327132703280b17451213032107194753271327451b251a5412130321071942153b052753271326570b4607460764021303210215391b064904390213032107094b051405121505310 1 11 (29732562025367) box23068_0_gram6 box23068_0_gram7
private theorem box23068_0_gram5_checked : box23068_0_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_0_gram5_run box23068_0_gram5_left_eq box23068_0_gram5_right_eq box23068_0_gram6_checked box23068_0_gram7_checked

private def box23068_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram4_right.bind (run row23068Orientation.signs 32 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352954191b06590b9603210b0956593215354b180b19541953191b0b960b460321063b9b09595b154b1b371b75191b0b960b460b0527132b251b051215095305310))).map Grid.toRows)
private def box23068_0_gram8_run0 : Option (Grid 12) := box23068_0_gram8_run0Rows.map Grid.ofRows
private theorem box23068_0_gram8_run0_eq : (box23068_0_gram4_right.bind (run row23068Orientation.signs 32 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352954191b06590b9603210b0956593215354b180b19541953191b0b960b460321063b9b09595b154b1b371b75191b0b960b460b0527132b251b051215095305310)) = box23068_0_gram8_run0 := by decide +kernel

private def box23068_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram8_run0.bind (run row23068Orientation.signs 23 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352))).map Grid.toRows)
private def box23068_0_gram8_run32 : Option (Grid 12) := box23068_0_gram8_run32Rows.map Grid.ofRows
private theorem box23068_0_gram8_run32_eq : (box23068_0_gram8_run0.bind (run row23068Orientation.signs 23 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352)) = box23068_0_gram8_run32 := by decide +kernel

private theorem box23068_0_gram8_run : box23068_0_gram4_right.bind (run row23068Orientation.signs 55 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352954191b06590b9603210b0956593215354b180b19541953191b0b960b460321063b9b09595b154b1b371b75191b0b960b460b0527132b251b051215095305310) = box23068_0_gram8_run32 :=
  run_from_eq row23068Orientation.signs 32 23 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352954191b06590b9603210b0956593215354b180b19541953191b0b960b460321063b9b09595b154b1b371b75191b0b960b460b0527132b251b051215095305310 box23068_0_gram8_run0_eq (box23068_0_gram8_run32_eq)

def box23068_0_gram8 : Tree 12 := .close 55 0x74a884a7879587a485937453753298b1b981846143519541843081b991b898b686b1439191b061b0b09561936352954191b06590b9603210b0956593215354b180b19541953191b0b960b460321063b9b09595b154b1b371b75191b0b960b460b0527132b251b051215095305310
private theorem box23068_0_gram8_checked : box23068_0_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram8_run (by decide +kernel)

def box23068_0_gram4 : Tree 12 := .split 12 0xb796719491b0b96054b1b941b460b052b251b05121303210 0 5 (182539309845540) box23068_0_gram5 box23068_0_gram8
private theorem box23068_0_gram4_checked : box23068_0_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_0_gram4_run box23068_0_gram4_left_eq box23068_0_gram4_right_eq box23068_0_gram5_checked box23068_0_gram8_checked

private def box23068_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram3_right.bind (run row23068Orientation.signs 4 0xb960421085b1b051))).map Grid.toRows)
private def box23068_0_gram9_run0 : Option (Grid 12) := box23068_0_gram9_run0Rows.map Grid.ofRows
private theorem box23068_0_gram9_run0_eq : (box23068_0_gram3_right.bind (run row23068Orientation.signs 4 0xb960421085b1b051)) = box23068_0_gram9_run0 := by decide +kernel

private theorem box23068_0_gram9_run : box23068_0_gram3_right.bind (run row23068Orientation.signs 4 0xb960421085b1b051) = box23068_0_gram9_run0 :=
  box23068_0_gram9_run0_eq

private def box23068_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram9_run0 0 0 0 5 (182539309845540) false).map Grid.toRows)
private def box23068_0_gram9_left : Option (Grid 12) := box23068_0_gram9_leftRows.map Grid.ofRows
private theorem box23068_0_gram9_left_eq : splitChild? row23068Orientation.signs box23068_0_gram9_run0 0 0 0 5 (182539309845540) false = box23068_0_gram9_left := by decide +kernel

private def box23068_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram9_run0 0 0 0 5 (182539309845540) true).map Grid.toRows)
private def box23068_0_gram9_right : Option (Grid 12) := box23068_0_gram9_rightRows.map Grid.ofRows
private theorem box23068_0_gram9_right_eq : splitChild? row23068Orientation.signs box23068_0_gram9_run0 0 0 0 5 (182539309845540) true = box23068_0_gram9_right := by decide +kernel

private def box23068_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram9_left.bind (run row23068Orientation.signs 23 0x21537132213032107632703221303210719487532153635265b091b0b4608430823021303210b051805121505310))).map Grid.toRows)
private def box23068_0_gram10_run0 : Option (Grid 12) := box23068_0_gram10_run0Rows.map Grid.ofRows
private theorem box23068_0_gram10_run0_eq : (box23068_0_gram9_left.bind (run row23068Orientation.signs 23 0x21537132213032107632703221303210719487532153635265b091b0b4608430823021303210b051805121505310)) = box23068_0_gram10_run0 := by decide +kernel

private theorem box23068_0_gram10_run : box23068_0_gram9_left.bind (run row23068Orientation.signs 23 0x21537132213032107632703221303210719487532153635265b091b0b4608430823021303210b051805121505310) = box23068_0_gram10_run0 :=
  box23068_0_gram10_run0_eq

private def box23068_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram10_run0 0 0 1 11 (61977929928282) false).map Grid.toRows)
private def box23068_0_gram10_left : Option (Grid 12) := box23068_0_gram10_leftRows.map Grid.ofRows
private theorem box23068_0_gram10_left_eq : splitChild? row23068Orientation.signs box23068_0_gram10_run0 0 0 1 11 (61977929928282) false = box23068_0_gram10_left := by decide +kernel

private def box23068_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram10_run0 0 0 1 11 (61977929928282) true).map Grid.toRows)
private def box23068_0_gram10_right : Option (Grid 12) := box23068_0_gram10_rightRows.map Grid.ofRows
private theorem box23068_0_gram10_right_eq : splitChild? row23068Orientation.signs box23068_0_gram10_run0 0 0 1 11 (61977929928282) true = box23068_0_gram10_right := by decide +kernel

private def box23068_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram10_left.bind (run row23068Orientation.signs 32 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a18461936352605286b184b154b1ba71b7517451b351405165b061b0b490b960b460b31084a77194a184619387538253b762753285b184b154b1b781b751b251b051743191b07640))).map Grid.toRows)
private def box23068_0_gram11_run0 : Option (Grid 12) := box23068_0_gram11_run0Rows.map Grid.ofRows
private theorem box23068_0_gram11_run0_eq : (box23068_0_gram10_left.bind (run row23068Orientation.signs 32 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a18461936352605286b184b154b1ba71b7517451b351405165b061b0b490b960b460b31084a77194a184619387538253b762753285b184b154b1b781b751b251b051743191b07640)) = box23068_0_gram11_run0 := by decide +kernel

private def box23068_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram11_run0.bind (run row23068Orientation.signs 32 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a184619363526052))).map Grid.toRows)
private def box23068_0_gram11_run32 : Option (Grid 12) := box23068_0_gram11_run32Rows.map Grid.ofRows
private theorem box23068_0_gram11_run32_eq : (box23068_0_gram11_run0.bind (run row23068Orientation.signs 32 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a184619363526052)) = box23068_0_gram11_run32 := by decide +kernel

private def box23068_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram11_run32.bind (run row23068Orientation.signs 2 0xa2414231))).map Grid.toRows)
private def box23068_0_gram11_run64 : Option (Grid 12) := box23068_0_gram11_run64Rows.map Grid.ofRows
private theorem box23068_0_gram11_run64_eq : (box23068_0_gram11_run32.bind (run row23068Orientation.signs 2 0xa2414231)) = box23068_0_gram11_run64 := by decide +kernel

private theorem box23068_0_gram11_run : box23068_0_gram10_left.bind (run row23068Orientation.signs 66 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a18461936352605286b184b154b1ba71b7517451b351405165b061b0b490b960b460b31084a77194a184619387538253b762753285b184b154b1b781b751b251b051743191b07640) = box23068_0_gram11_run64 :=
  run_from_eq row23068Orientation.signs 32 34 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a18461936352605286b184b154b1ba71b7517451b351405165b061b0b490b960b460b31084a77194a184619387538253b762753285b184b154b1b781b751b251b051743191b07640 box23068_0_gram11_run0_eq (run_from_eq row23068Orientation.signs 32 2 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a184619363526052 box23068_0_gram11_run32_eq (box23068_0_gram11_run64_eq))

def box23068_0_gram11 : Tree 12 := .close 66 0xa24142314270a1b874a842a884a743a7a1b481a4709487a3a273a17387b1b7a1ba818461b75174514051ba4161b0b4906490b960b460a3b8a1b87194a18461936352605286b184b154b1ba71b7517451b351405165b061b0b490b960b460b31084a77194a184619387538253b762753285b184b154b1b781b751b251b051743191b07640
private theorem box23068_0_gram11_checked : box23068_0_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram11_run (by decide +kernel)

private def box23068_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram10_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b174b154b1b781ba71b751b351405165b091b061b0b490b960b460b310b7a884a761b5b7857194a184875382537532713285b184b154b1ba81b051743121303210))).map Grid.toRows)
private def box23068_0_gram12_run0 : Option (Grid 12) := box23068_0_gram12_run0Rows.map Grid.ofRows
private theorem box23068_0_gram12_run0_eq : (box23068_0_gram10_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b174b154b1b781ba71b751b351405165b091b061b0b490b960b460b310b7a884a761b5b7857194a184875382537532713285b184b154b1ba81b051743121303210)) = box23068_0_gram12_run0 := by decide +kernel

private def box23068_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram12_run0.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b1))).map Grid.toRows)
private def box23068_0_gram12_run32 : Option (Grid 12) := box23068_0_gram12_run32Rows.map Grid.ofRows
private theorem box23068_0_gram12_run32_eq : (box23068_0_gram12_run0.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b1)) = box23068_0_gram12_run32 := by decide +kernel

private def box23068_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram12_run32.bind (run row23068Orientation.signs 2 0xa14343a2))).map Grid.toRows)
private def box23068_0_gram12_run64 : Option (Grid 12) := box23068_0_gram12_run64Rows.map Grid.ofRows
private theorem box23068_0_gram12_run64_eq : (box23068_0_gram12_run32.bind (run row23068Orientation.signs 2 0xa14343a2)) = box23068_0_gram12_run64 := by decide +kernel

private theorem box23068_0_gram12_run : box23068_0_gram10_right.bind (run row23068Orientation.signs 66 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b174b154b1b781ba71b751b351405165b091b061b0b490b960b460b310b7a884a761b5b7857194a184875382537532713285b184b154b1ba81b051743121303210) = box23068_0_gram12_run64 :=
  run_from_eq row23068Orientation.signs 32 34 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b174b154b1b781ba71b751b351405165b091b061b0b490b960b460b310b7a884a761b5b7857194a184875382537532713285b184b154b1ba81b051743121303210 box23068_0_gram12_run0_eq (run_from_eq row23068Orientation.signs 32 2 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b1 box23068_0_gram12_run32_eq (box23068_0_gram12_run64_eq))

def box23068_0_gram12 : Tree 12 := .close 66 0xa14343a2a342a142a1324371423143214390a3b874a842a884a7719487a3a27374b1ba814381ba718461b75140516490b460a3b8a1b8b7a861b57194a184605286b184b174b154b1b781ba71b751b351405165b091b061b0b490b960b460b310b7a884a761b5b7857194a184875382537532713285b184b154b1ba81b051743121303210
private theorem box23068_0_gram12_checked : box23068_0_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram12_run (by decide +kernel)

def box23068_0_gram10 : Tree 12 := .split 23 0x21537132213032107632703221303210719487532153635265b091b0b4608430823021303210b051805121505310 1 11 (61977929928282) box23068_0_gram11 box23068_0_gram12
private theorem box23068_0_gram10_checked : box23068_0_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box23068_0_gram10_run box23068_0_gram10_left_eq box23068_0_gram10_right_eq box23068_0_gram11_checked box23068_0_gram12_checked

private def box23068_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram9_right.bind (run row23068Orientation.signs 22 0x71947532713274313210b7967194a1842153713284b191b0b960b460843032102153b0514231215095305310))).map Grid.toRows)
private def box23068_0_gram13_run0 : Option (Grid 12) := box23068_0_gram13_run0Rows.map Grid.ofRows
private theorem box23068_0_gram13_run0_eq : (box23068_0_gram9_right.bind (run row23068Orientation.signs 22 0x71947532713274313210b7967194a1842153713284b191b0b960b460843032102153b0514231215095305310)) = box23068_0_gram13_run0 := by decide +kernel

private theorem box23068_0_gram13_run : box23068_0_gram9_right.bind (run row23068Orientation.signs 22 0x71947532713274313210b7967194a1842153713284b191b0b960b460843032102153b0514231215095305310) = box23068_0_gram13_run0 :=
  box23068_0_gram13_run0_eq

private def box23068_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram13_run0 0 0 1 11 (61977929928282) false).map Grid.toRows)
private def box23068_0_gram13_left : Option (Grid 12) := box23068_0_gram13_leftRows.map Grid.ofRows
private theorem box23068_0_gram13_left_eq : splitChild? row23068Orientation.signs box23068_0_gram13_run0 0 0 1 11 (61977929928282) false = box23068_0_gram13_left := by decide +kernel

private def box23068_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram13_run0 0 0 1 11 (61977929928282) true).map Grid.toRows)
private def box23068_0_gram13_right : Option (Grid 12) := box23068_0_gram13_rightRows.map Grid.ofRows
private theorem box23068_0_gram13_right_eq : splitChild? row23068Orientation.signs box23068_0_gram13_run0 0 0 1 11 (61977929928282) true = box23068_0_gram13_right := by decide +kernel

private def box23068_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram13_left.bind (run row23068Orientation.signs 32 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981ba71b75143519541a3b84297b7967194a184985384b154b14391b7817451ba4195419531923191b0b490b960b4608430875385b154b180b1b751b351b051b310))).map Grid.toRows)
private def box23068_0_gram14_run0 : Option (Grid 12) := box23068_0_gram14_run0Rows.map Grid.ofRows
private theorem box23068_0_gram14_run0_eq : (box23068_0_gram13_left.bind (run row23068Orientation.signs 32 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981ba71b75143519541a3b84297b7967194a184985384b154b14391b7817451ba4195419531923191b0b490b960b4608430875385b154b180b1b751b351b051b310)) = box23068_0_gram14_run0 := by decide +kernel

private def box23068_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram14_run0.bind (run row23068Orientation.signs 15 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981))).map Grid.toRows)
private def box23068_0_gram14_run32 : Option (Grid 12) := box23068_0_gram14_run32Rows.map Grid.ofRows
private theorem box23068_0_gram14_run32_eq : (box23068_0_gram14_run0.bind (run row23068Orientation.signs 15 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981)) = box23068_0_gram14_run32 := by decide +kernel

private theorem box23068_0_gram14_run : box23068_0_gram13_left.bind (run row23068Orientation.signs 47 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981ba71b75143519541a3b84297b7967194a184985384b154b14391b7817451ba4195419531923191b0b490b960b4608430875385b154b180b1b751b351b051b310) = box23068_0_gram14_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981ba71b75143519541a3b84297b7967194a184985384b154b14391b7817451ba4195419531923191b0b490b960b4608430875385b154b180b1b751b351b051b310 box23068_0_gram14_run0_eq (box23068_0_gram14_run32_eq)

def box23068_0_gram14 : Tree 12 := .close 47 0xa273a24343a24371a3b874a884a78795719487a3a2734273745398b1b981ba71b75143519541a3b84297b7967194a184985384b154b14391b7817451ba4195419531923191b0b490b960b4608430875385b154b180b1b751b351b051b310
private theorem box23068_0_gram14_checked : box23068_0_gram14.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box23068_0_gram14_run (by decide +kernel)

private def box23068_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_gram13_right.bind (run row23068Orientation.signs 26 0x71a4a194a132a941a9b8a3b8a1b898b3a273ba7191b0b960a3b8a1b8b7a8b375a184875385b184b1ba71b751b351b051ba41b310))).map Grid.toRows)
private def box23068_0_gram15_run0 : Option (Grid 12) := box23068_0_gram15_run0Rows.map Grid.ofRows
private theorem box23068_0_gram15_run0_eq : (box23068_0_gram13_right.bind (run row23068Orientation.signs 26 0x71a4a194a132a941a9b8a3b8a1b898b3a273ba7191b0b960a3b8a1b8b7a8b375a184875385b184b1ba71b751b351b051ba41b310)) = box23068_0_gram15_run0 := by decide +kernel

private theorem box23068_0_gram15_run : box23068_0_gram13_right.bind (run row23068Orientation.signs 26 0x71a4a194a132a941a9b8a3b8a1b898b3a273ba7191b0b960a3b8a1b8b7a8b375a184875385b184b1ba71b751b351b051ba41b310) = box23068_0_gram15_run0 :=
  box23068_0_gram15_run0_eq

def box23068_0_gram15 : Tree 12 := .close 26 0x71a4a194a132a941a9b8a3b8a1b898b3a273ba7191b0b960a3b8a1b8b7a8b375a184875385b184b1ba71b751b351b051ba41b310
private theorem box23068_0_gram15_checked : box23068_0_gram15.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box23068_0_gram15_run (by decide +kernel)

def box23068_0_gram13 : Tree 12 := .split 22 0x71947532713274313210b7967194a1842153713284b191b0b960b460843032102153b0514231215095305310 1 11 (61977929928282) box23068_0_gram14 box23068_0_gram15
private theorem box23068_0_gram13_checked : box23068_0_gram13.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram13_run box23068_0_gram13_left_eq box23068_0_gram13_right_eq box23068_0_gram14_checked box23068_0_gram15_checked

def box23068_0_gram9 : Tree 12 := .split 4 0xb960421085b1b051 0 5 (182539309845540) box23068_0_gram10 box23068_0_gram13
private theorem box23068_0_gram9_checked : box23068_0_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram9_run box23068_0_gram9_left_eq box23068_0_gram9_right_eq box23068_0_gram10_checked box23068_0_gram13_checked

def box23068_0_gram3 : Tree 12 := .split 22 0x7460213032102153703276902130321070947460213021537032769032107094215374602130321021535310 1 11 (45855245976825) box23068_0_gram4 box23068_0_gram9
private theorem box23068_0_gram3_checked : box23068_0_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_0_gram3_run box23068_0_gram3_left_eq box23068_0_gram3_right_eq box23068_0_gram4_checked box23068_0_gram9_checked

def box23068_0_gram1 : Tree 12 := .split 8 0x70325021213042103210215321303210 0 5 (160921300645635) box23068_0_gram2 box23068_0_gram3
theorem box23068_0_gram1_checked : box23068_0_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_0_gram1_run box23068_0_gram1_left_eq box23068_0_gram1_right_eq box23068_0_gram2_checked box23068_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
