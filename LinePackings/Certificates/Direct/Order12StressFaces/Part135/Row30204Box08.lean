module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30204_8_start : Option (Grid 12) := box30204_8_startRows.map Grid.ofRows
private theorem box30204_8_start_eq : (some (angleStart row30204Pattern row30204Cuts (207112806300908, 207482242207841))) = box30204_8_start := by decide +kernel

private def box30204_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_start.bind (run row30204Orientation.signs 9 0xb4a8a8949864a397439798a682a642a66194))).map Grid.toRows)
private def box30204_8_gram0_run0 : Option (Grid 12) := box30204_8_gram0_run0Rows.map Grid.ofRows
private theorem box30204_8_gram0_run0_eq : (box30204_8_start.bind (run row30204Orientation.signs 9 0xb4a8a8949864a397439798a682a642a66194)) = box30204_8_gram0_run0 := by decide +kernel

private theorem box30204_8_gram0_run : box30204_8_start.bind (run row30204Orientation.signs 9 0xb4a8a8949864a397439798a682a642a66194) = box30204_8_gram0_run0 :=
  box30204_8_gram0_run0_eq

private def box30204_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram0_run0 0 0 3 4 (81127289752140) false).map Grid.toRows)
private def box30204_8_gram0_left : Option (Grid 12) := box30204_8_gram0_leftRows.map Grid.ofRows
private theorem box30204_8_gram0_left_eq : splitChild? row30204Orientation.signs box30204_8_gram0_run0 0 0 3 4 (81127289752140) false = box30204_8_gram0_left := by decide +kernel

private def box30204_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram0_run0 0 0 3 4 (81127289752140) true).map Grid.toRows)
private def box30204_8_gram0_right : Option (Grid 12) := box30204_8_gram0_rightRows.map Grid.ofRows
private theorem box30204_8_gram0_right_eq : splitChild? row30204Orientation.signs box30204_8_gram0_run0 0 0 3 4 (81127289752140) true = box30204_8_gram0_right := by decide +kernel

private def box30204_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram0_left.bind (run row30204Orientation.signs 1 0xa394))).map Grid.toRows)
private def box30204_8_gram1_run0 : Option (Grid 12) := box30204_8_gram1_run0Rows.map Grid.ofRows
private theorem box30204_8_gram1_run0_eq : (box30204_8_gram0_left.bind (run row30204Orientation.signs 1 0xa394)) = box30204_8_gram1_run0 := by decide +kernel

private theorem box30204_8_gram1_run : box30204_8_gram0_left.bind (run row30204Orientation.signs 1 0xa394) = box30204_8_gram1_run0 :=
  box30204_8_gram1_run0_eq

private def box30204_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram1_run0 0 0 3 4 (52222348307027) false).map Grid.toRows)
private def box30204_8_gram1_left : Option (Grid 12) := box30204_8_gram1_leftRows.map Grid.ofRows
private theorem box30204_8_gram1_left_eq : splitChild? row30204Orientation.signs box30204_8_gram1_run0 0 0 3 4 (52222348307027) false = box30204_8_gram1_left := by decide +kernel

private def box30204_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram1_run0 0 0 3 4 (52222348307027) true).map Grid.toRows)
private def box30204_8_gram1_right : Option (Grid 12) := box30204_8_gram1_rightRows.map Grid.ofRows
private theorem box30204_8_gram1_right_eq : splitChild? row30204Orientation.signs box30204_8_gram1_run0 0 0 3 4 (52222348307027) true = box30204_8_gram1_right := by decide +kernel

private def box30204_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram1_left.bind (run row30204Orientation.signs 11 0x406360724031312076a376937493215332a793a6a364))).map Grid.toRows)
private def box30204_8_gram2_run0 : Option (Grid 12) := box30204_8_gram2_run0Rows.map Grid.ofRows
private theorem box30204_8_gram2_run0_eq : (box30204_8_gram1_left.bind (run row30204Orientation.signs 11 0x406360724031312076a376937493215332a793a6a364)) = box30204_8_gram2_run0 := by decide +kernel

private theorem box30204_8_gram2_run : box30204_8_gram1_left.bind (run row30204Orientation.signs 11 0x406360724031312076a376937493215332a793a6a364) = box30204_8_gram2_run0 :=
  box30204_8_gram2_run0_eq

private def box30204_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram2_run0 0 0 3 4 (37769877584470) false).map Grid.toRows)
private def box30204_8_gram2_left : Option (Grid 12) := box30204_8_gram2_leftRows.map Grid.ofRows
private theorem box30204_8_gram2_left_eq : splitChild? row30204Orientation.signs box30204_8_gram2_run0 0 0 3 4 (37769877584470) false = box30204_8_gram2_left := by decide +kernel

private def box30204_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram2_run0 0 0 3 4 (37769877584470) true).map Grid.toRows)
private def box30204_8_gram2_right : Option (Grid 12) := box30204_8_gram2_rightRows.map Grid.ofRows
private theorem box30204_8_gram2_right_eq : splitChild? row30204Orientation.signs box30204_8_gram2_run0 0 0 3 4 (37769877584470) true = box30204_8_gram2_right := by decide +kernel

private def box30204_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram2_left.bind (run row30204Orientation.signs 18 0x32644283823032a7a2969264326442639230423032a790849864a3644083406386438043))).map Grid.toRows)
private def box30204_8_gram3_run0 : Option (Grid 12) := box30204_8_gram3_run0Rows.map Grid.ofRows
private theorem box30204_8_gram3_run0_eq : (box30204_8_gram2_left.bind (run row30204Orientation.signs 18 0x32644283823032a7a2969264326442639230423032a790849864a3644083406386438043)) = box30204_8_gram3_run0 := by decide +kernel

private theorem box30204_8_gram3_run : box30204_8_gram2_left.bind (run row30204Orientation.signs 18 0x32644283823032a7a2969264326442639230423032a790849864a3644083406386438043) = box30204_8_gram3_run0 :=
  box30204_8_gram3_run0_eq

def box30204_8_gram3 : Tree 12 := .close 18 0x32644283823032a7a2969264326442639230423032a790849864a3644083406386438043
private theorem box30204_8_gram3_checked : box30204_8_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30204_8_gram3_run (by decide +kernel)

private def box30204_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram2_right.bind (run row30204Orientation.signs 32 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a0634063214380436043b0a240313120421021bab2a8608797a687943264a16476a37693749342634063614382304230312032a7608793a6a8949864a3648763874386438043))).map Grid.toRows)
private def box30204_8_gram4_run0 : Option (Grid 12) := box30204_8_gram4_run0Rows.map Grid.ofRows
private theorem box30204_8_gram4_run0_eq : (box30204_8_gram2_right.bind (run row30204Orientation.signs 32 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a0634063214380436043b0a240313120421021bab2a8608797a687943264a16476a37693749342634063614382304230312032a7608793a6a8949864a3648763874386438043)) = box30204_8_gram4_run0 := by decide +kernel

private def box30204_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram4_run0.bind (run row30204Orientation.signs 32 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a06340632143))).map Grid.toRows)
private def box30204_8_gram4_run32 : Option (Grid 12) := box30204_8_gram4_run32Rows.map Grid.ofRows
private theorem box30204_8_gram4_run32_eq : (box30204_8_gram4_run0.bind (run row30204Orientation.signs 32 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a06340632143)) = box30204_8_gram4_run32 := by decide +kernel

private def box30204_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram4_run32.bind (run row30204Orientation.signs 32 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b175926482643264))).map Grid.toRows)
private def box30204_8_gram4_run64 : Option (Grid 12) := box30204_8_gram4_run64Rows.map Grid.ofRows
private theorem box30204_8_gram4_run64_eq : (box30204_8_gram4_run32.bind (run row30204Orientation.signs 32 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b175926482643264)) = box30204_8_gram4_run64 := by decide +kernel

private def box30204_8_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram4_run64.bind (run row30204Orientation.signs 2 0x603260b1))).map Grid.toRows)
private def box30204_8_gram4_run96 : Option (Grid 12) := box30204_8_gram4_run96Rows.map Grid.ofRows
private theorem box30204_8_gram4_run96_eq : (box30204_8_gram4_run64.bind (run row30204Orientation.signs 2 0x603260b1)) = box30204_8_gram4_run96 := by decide +kernel

private theorem box30204_8_gram4_run : box30204_8_gram2_right.bind (run row30204Orientation.signs 98 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a0634063214380436043b0a240313120421021bab2a8608797a687943264a16476a37693749342634063614382304230312032a7608793a6a8949864a3648763874386438043) = box30204_8_gram4_run96 :=
  run_from_eq row30204Orientation.signs 32 66 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a0634063214380436043b0a240313120421021bab2a8608797a687943264a16476a37693749342634063614382304230312032a7608793a6a8949864a3648763874386438043 box30204_8_gram4_run0_eq (run_from_eq row30204Orientation.signs 32 34 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a06340632143 box30204_8_gram4_run32_eq (run_from_eq row30204Orientation.signs 32 2 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b175926482643264 box30204_8_gram4_run64_eq (box30204_8_gram4_run96_eq)))

def box30204_8_gram4 : Tree 12 := .close 98 0x603260b1b6916120b0a832a7a29672b5b175926432647193b783426391436143604387a2a0726032b39142314031b7a082303120b0a832a7a29672b5b1759264826432647193426391432143b0a2a072b7a031204210b2a832a7a296926432647093a0639243214390436043b0a24031b2a082a031204210b0a890763264a0634063214380436043b0a240313120421021bab2a8608797a687943264a16476a37693749342634063614382304230312032a7608793a6a8949864a3648763874386438043
private theorem box30204_8_gram4_checked : box30204_8_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box30204_8_gram4_run (by decide +kernel)

def box30204_8_gram2 : Tree 12 := .split 11 0x406360724031312076a376937493215332a793a6a364 3 4 (37769877584470) box30204_8_gram3 box30204_8_gram4
private theorem box30204_8_gram2_checked : box30204_8_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30204_8_gram2_run box30204_8_gram2_left_eq box30204_8_gram2_right_eq box30204_8_gram3_checked box30204_8_gram4_checked

private theorem box30204_8_gram5_run : box30204_8_gram1_right.bind (run row30204Orientation.signs 0 0x0) = box30204_8_gram1_right :=
  run_from_zero row30204Orientation.signs 0 box30204_8_gram1_right

private def box30204_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram1_right 0 0 3 4 (66674819029583) false).map Grid.toRows)
private def box30204_8_gram5_left : Option (Grid 12) := box30204_8_gram5_leftRows.map Grid.ofRows
private theorem box30204_8_gram5_left_eq : splitChild? row30204Orientation.signs box30204_8_gram1_right 0 0 3 4 (66674819029583) false = box30204_8_gram5_left := by decide +kernel

private def box30204_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram1_right 0 0 3 4 (66674819029583) true).map Grid.toRows)
private def box30204_8_gram5_right : Option (Grid 12) := box30204_8_gram5_rightRows.map Grid.ofRows
private theorem box30204_8_gram5_right_eq : splitChild? row30204Orientation.signs box30204_8_gram1_right 0 0 3 4 (66674819029583) true = box30204_8_gram5_right := by decide +kernel

private def box30204_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram5_left.bind (run row30204Orientation.signs 13 0x823090848043403131404063607297a376a3769332a793a6a364))).map Grid.toRows)
private def box30204_8_gram6_run0 : Option (Grid 12) := box30204_8_gram6_run0Rows.map Grid.ofRows
private theorem box30204_8_gram6_run0_eq : (box30204_8_gram5_left.bind (run row30204Orientation.signs 13 0x823090848043403131404063607297a376a3769332a793a6a364)) = box30204_8_gram6_run0 := by decide +kernel

private theorem box30204_8_gram6_run : box30204_8_gram5_left.bind (run row30204Orientation.signs 13 0x823090848043403131404063607297a376a3769332a793a6a364) = box30204_8_gram6_run0 :=
  box30204_8_gram6_run0_eq

private def box30204_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram6_run0 0 0 3 4 (59448583668305) false).map Grid.toRows)
private def box30204_8_gram6_left : Option (Grid 12) := box30204_8_gram6_leftRows.map Grid.ofRows
private theorem box30204_8_gram6_left_eq : splitChild? row30204Orientation.signs box30204_8_gram6_run0 0 0 3 4 (59448583668305) false = box30204_8_gram6_left := by decide +kernel

private def box30204_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram6_run0 0 0 3 4 (59448583668305) true).map Grid.toRows)
private def box30204_8_gram6_right : Option (Grid 12) := box30204_8_gram6_rightRows.map Grid.ofRows
private theorem box30204_8_gram6_right_eq : splitChild? row30204Orientation.signs box30204_8_gram6_run0 0 0 3 4 (59448583668305) true = box30204_8_gram6_right := by decide +kernel

private def box30204_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram6_left.bind (run row30204Orientation.signs 32 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043b0a240313190b0a8908497a340639143a04380436043b0a24031312021bab4a8b2a8ba98b49832a7608793a6a89487949864a364a16474934063864361433140))).map Grid.toRows)
private def box30204_8_gram7_run0 : Option (Grid 12) := box30204_8_gram7_run0Rows.map Grid.ofRows
private theorem box30204_8_gram7_run0_eq : (box30204_8_gram6_left.bind (run row30204Orientation.signs 32 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043b0a240313190b0a8908497a340639143a04380436043b0a24031312021bab4a8b2a8ba98b49832a7608793a6a89487949864a364a16474934063864361433140)) = box30204_8_gram7_run0 := by decide +kernel

private def box30204_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram7_run0.bind (run row30204Orientation.signs 20 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043))).map Grid.toRows)
private def box30204_8_gram7_run32 : Option (Grid 12) := box30204_8_gram7_run32Rows.map Grid.ofRows
private theorem box30204_8_gram7_run32_eq : (box30204_8_gram7_run0.bind (run row30204Orientation.signs 20 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043)) = box30204_8_gram7_run32 := by decide +kernel

private theorem box30204_8_gram7_run : box30204_8_gram6_left.bind (run row30204Orientation.signs 52 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043b0a240313190b0a8908497a340639143a04380436043b0a24031312021bab4a8b2a8ba98b49832a7608793a6a89487949864a364a16474934063864361433140) = box30204_8_gram7_run32 :=
  run_from_eq row30204Orientation.signs 32 20 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043b0a240313190b0a8908497a340639143a04380436043b0a24031312021bab4a8b2a8ba98b49832a7608793a6a89487949864a364a16474934063864361433140 box30204_8_gram7_run0_eq (box30204_8_gram7_run32_eq)

def box30204_8_gram7 : Tree 12 := .close 52 0x91b8b17591847193b783874391438143b391b7a0319081b9b175b794749371937093a06391439043b0a240313190b0a8908497a340639143a04380436043b0a24031312021bab4a8b2a8ba98b49832a7608793a6a89487949864a364a16474934063864361433140
private theorem box30204_8_gram7_checked : box30204_8_gram7.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box30204_8_gram7_run (by decide +kernel)

private def box30204_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram6_right.bind (run row30204Orientation.signs 32 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083a0638743914361438043b0a2403131908230312082ba21bab6a8b4a8b2a8ba98b49832a793a69076a8948794908490749864a3645364a1647463406386436143))).map Grid.toRows)
private def box30204_8_gram8_run0 : Option (Grid 12) := box30204_8_gram8_run0Rows.map Grid.ofRows
private theorem box30204_8_gram8_run0_eq : (box30204_8_gram6_right.bind (run row30204Orientation.signs 32 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083a0638743914361438043b0a2403131908230312082ba21bab6a8b4a8b2a8ba98b49832a793a69076a8948794908490749864a3645364a1647463406386436143)) = box30204_8_gram8_run0 := by decide +kernel

private def box30204_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram8_run0.bind (run row30204Orientation.signs 32 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083))).map Grid.toRows)
private def box30204_8_gram8_run32 : Option (Grid 12) := box30204_8_gram8_run32Rows.map Grid.ofRows
private theorem box30204_8_gram8_run32_eq : (box30204_8_gram8_run0.bind (run row30204Orientation.signs 32 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083)) = box30204_8_gram8_run32 := by decide +kernel

private def box30204_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram8_run32.bind (run row30204Orientation.signs 32 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8))).map Grid.toRows)
private def box30204_8_gram8_run64 : Option (Grid 12) := box30204_8_gram8_run64Rows.map Grid.ofRows
private theorem box30204_8_gram8_run64_eq : (box30204_8_gram8_run32.bind (run row30204Orientation.signs 32 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8)) = box30204_8_gram8_run64 := by decide +kernel

private def box30204_8_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram8_run64.bind (run row30204Orientation.signs 8 0x31b8319771b57195b175b1a49184a164))).map Grid.toRows)
private def box30204_8_gram8_run96 : Option (Grid 12) := box30204_8_gram8_run96Rows.map Grid.ofRows
private theorem box30204_8_gram8_run96_eq : (box30204_8_gram8_run64.bind (run row30204Orientation.signs 8 0x31b8319771b57195b175b1a49184a164)) = box30204_8_gram8_run96 := by decide +kernel

private theorem box30204_8_gram8_run : box30204_8_gram6_right.bind (run row30204Orientation.signs 104 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083a0638743914361438043b0a2403131908230312082ba21bab6a8b4a8b2a8ba98b49832a793a69076a8948794908490749864a3645364a1647463406386436143) = box30204_8_gram8_run96 :=
  run_from_eq row30204Orientation.signs 32 72 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083a0638743914361438043b0a2403131908230312082ba21bab6a8b4a8b2a8ba98b49832a793a69076a8948794908490749864a3645364a1647463406386436143 box30204_8_gram8_run0_eq (run_from_eq row30204Orientation.signs 32 40 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083 box30204_8_gram8_run32_eq (run_from_eq row30204Orientation.signs 32 8 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8 box30204_8_gram8_run64_eq (box30204_8_gram8_run96_eq)))

def box30204_8_gram8 : Tree 12 := .close 104 0x31b8319771b57195b175b1a49184a164816495b3b79371936143b391b7a0312081b932a7a286218672b5b1759184618495748164a1937193709391439043b0a2b7a0b2a03190612082ba81b9b2a8b0a8a286218690847093a063906340639143814361436043b0a2a0b160b1403182a0319082bab3a8b2a8b0a8a2869076a1b4ba94b3949074a16497a376a3a0837083a0638743914361438043b0a2403131908230312082ba21bab6a8b4a8b2a8ba98b49832a793a69076a8948794908490749864a3645364a1647463406386436143
private theorem box30204_8_gram8_checked : box30204_8_gram8.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30204_8_gram8_run (by decide +kernel)

def box30204_8_gram6 : Tree 12 := .split 13 0x823090848043403131404063607297a376a3769332a793a6a364 3 4 (59448583668305) box30204_8_gram7 box30204_8_gram8
private theorem box30204_8_gram6_checked : box30204_8_gram6.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box30204_8_gram6_run box30204_8_gram6_left_eq box30204_8_gram6_right_eq box30204_8_gram7_checked box30204_8_gram8_checked

private def box30204_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram5_right.bind (run row30204Orientation.signs 32 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072823082bab3a8b2a897a674a64286ba94b394618476a380a34263a0636072823082ba81b9b4a8ba98b49832a793a6a8949864a364536432648643764395438043))).map Grid.toRows)
private def box30204_8_gram9_run0 : Option (Grid 12) := box30204_8_gram9_run0Rows.map Grid.ofRows
private theorem box30204_8_gram9_run0_eq : (box30204_8_gram5_right.bind (run row30204Orientation.signs 32 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072823082bab3a8b2a897a674a64286ba94b394618476a380a34263a0636072823082ba81b9b4a8ba98b49832a793a6a8949864a364536432648643764395438043)) = box30204_8_gram9_run0 := by decide +kernel

private def box30204_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram9_run0.bind (run row30204Orientation.signs 32 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072))).map Grid.toRows)
private def box30204_8_gram9_run32 : Option (Grid 12) := box30204_8_gram9_run32Rows.map Grid.ofRows
private theorem box30204_8_gram9_run32_eq : (box30204_8_gram9_run0.bind (run row30204Orientation.signs 32 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072)) = box30204_8_gram9_run32 := by decide +kernel

private def box30204_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram9_run32.bind (run row30204Orientation.signs 32 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230))).map Grid.toRows)
private def box30204_8_gram9_run64 : Option (Grid 12) := box30204_8_gram9_run64Rows.map Grid.ofRows
private theorem box30204_8_gram9_run64_eq : (box30204_8_gram9_run32.bind (run row30204Orientation.signs 32 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230)) = box30204_8_gram9_run64 := by decide +kernel

private def box30204_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram9_run64.bind (run row30204Orientation.signs 4 0x81b9918481432143))).map Grid.toRows)
private def box30204_8_gram9_run96 : Option (Grid 12) := box30204_8_gram9_run96Rows.map Grid.ofRows
private theorem box30204_8_gram9_run96_eq : (box30204_8_gram9_run64.bind (run row30204Orientation.signs 4 0x81b9918481432143)) = box30204_8_gram9_run96 := by decide +kernel

private theorem box30204_8_gram9_run : box30204_8_gram5_right.bind (run row30204Orientation.signs 100 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072823082bab3a8b2a897a674a64286ba94b394618476a380a34263a0636072823082ba81b9b4a8ba98b49832a793a6a8949864a364536432648643764395438043) = box30204_8_gram9_run96 :=
  run_from_eq row30204Orientation.signs 32 68 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072823082bab3a8b2a897a674a64286ba94b394618476a380a34263a0636072823082ba81b9b4a8ba98b49832a793a6a8949864a364536432648643764395438043 box30204_8_gram9_run0_eq (run_from_eq row30204Orientation.signs 32 36 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072 box30204_8_gram9_run32_eq (run_from_eq row30204Orientation.signs 32 4 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230 box30204_8_gram9_run64_eq (box30204_8_gram9_run96_eq)))

private def box30204_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram9_run96 0 0 3 4 (73901054390861) false).map Grid.toRows)
private def box30204_8_gram9_left : Option (Grid 12) := box30204_8_gram9_leftRows.map Grid.ofRows
private theorem box30204_8_gram9_left_eq : splitChild? row30204Orientation.signs box30204_8_gram9_run96 0 0 3 4 (73901054390861) false = box30204_8_gram9_left := by decide +kernel

private def box30204_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram9_run96 0 0 3 4 (73901054390861) true).map Grid.toRows)
private def box30204_8_gram9_right : Option (Grid 12) := box30204_8_gram9_rightRows.map Grid.ofRows
private theorem box30204_8_gram9_right_eq : splitChild? row30204Orientation.signs box30204_8_gram9_run96 0 0 3 4 (73901054390861) true = box30204_8_gram9_right := by decide +kernel

private def box30204_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram9_left.bind (run row30204Orientation.signs 32 0x61436142314242316130213031203210319797a642862186719591846184326495b397a376a3719381436143312082ba81b9b3a8ba98539793a6a28642862186a894918461849864a364864381436143))).map Grid.toRows)
private def box30204_8_gram10_run0 : Option (Grid 12) := box30204_8_gram10_run0Rows.map Grid.ofRows
private theorem box30204_8_gram10_run0_eq : (box30204_8_gram9_left.bind (run row30204Orientation.signs 32 0x61436142314242316130213031203210319797a642862186719591846184326495b397a376a3719381436143312082ba81b9b3a8ba98539793a6a28642862186a894918461849864a364864381436143)) = box30204_8_gram10_run0 := by decide +kernel

private def box30204_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram10_run0.bind (run row30204Orientation.signs 8 0x61436142314242316130213031203210))).map Grid.toRows)
private def box30204_8_gram10_run32 : Option (Grid 12) := box30204_8_gram10_run32Rows.map Grid.ofRows
private theorem box30204_8_gram10_run32_eq : (box30204_8_gram10_run0.bind (run row30204Orientation.signs 8 0x61436142314242316130213031203210)) = box30204_8_gram10_run32 := by decide +kernel

private theorem box30204_8_gram10_run : box30204_8_gram9_left.bind (run row30204Orientation.signs 40 0x61436142314242316130213031203210319797a642862186719591846184326495b397a376a3719381436143312082ba81b9b3a8ba98539793a6a28642862186a894918461849864a364864381436143) = box30204_8_gram10_run32 :=
  run_from_eq row30204Orientation.signs 32 8 0x61436142314242316130213031203210319797a642862186719591846184326495b397a376a3719381436143312082ba81b9b3a8ba98539793a6a28642862186a894918461849864a364864381436143 box30204_8_gram10_run0_eq (box30204_8_gram10_run32_eq)

def box30204_8_gram10 : Tree 12 := .close 40 0x61436142314242316130213031203210319797a642862186719591846184326495b397a376a3719381436143312082ba81b9b3a8ba98539793a6a28642862186a894918461849864a364864381436143
private theorem box30204_8_gram10_checked : box30204_8_gram10.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box30204_8_gram10_run (by decide +kernel)

private def box30204_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram9_right.bind (run row30204Orientation.signs 32 0xb165b1a4a184a164a182618265428142546182614261b6414231613021303120321082ba81b961b931b9b6a8b3a8b2a8ba98b49893a6a28642862186a894918461849864a3643264549386436543814361433120))).map Grid.toRows)
private def box30204_8_gram11_run0 : Option (Grid 12) := box30204_8_gram11_run0Rows.map Grid.ofRows
private theorem box30204_8_gram11_run0_eq : (box30204_8_gram9_right.bind (run row30204Orientation.signs 32 0xb165b1a4a184a164a182618265428142546182614261b6414231613021303120321082ba81b961b931b9b6a8b3a8b2a8ba98b49893a6a28642862186a894918461849864a3643264549386436543814361433120)) = box30204_8_gram11_run0 := by decide +kernel

private def box30204_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram11_run0.bind (run row30204Orientation.signs 10 0xb165b1a4a184a164a18261826542814254618261))).map Grid.toRows)
private def box30204_8_gram11_run32 : Option (Grid 12) := box30204_8_gram11_run32Rows.map Grid.ofRows
private theorem box30204_8_gram11_run32_eq : (box30204_8_gram11_run0.bind (run row30204Orientation.signs 10 0xb165b1a4a184a164a18261826542814254618261)) = box30204_8_gram11_run32 := by decide +kernel

private theorem box30204_8_gram11_run : box30204_8_gram9_right.bind (run row30204Orientation.signs 42 0xb165b1a4a184a164a182618265428142546182614261b6414231613021303120321082ba81b961b931b9b6a8b3a8b2a8ba98b49893a6a28642862186a894918461849864a3643264549386436543814361433120) = box30204_8_gram11_run32 :=
  run_from_eq row30204Orientation.signs 32 10 0xb165b1a4a184a164a182618265428142546182614261b6414231613021303120321082ba81b961b931b9b6a8b3a8b2a8ba98b49893a6a28642862186a894918461849864a3643264549386436543814361433120 box30204_8_gram11_run0_eq (box30204_8_gram11_run32_eq)

def box30204_8_gram11 : Tree 12 := .close 42 0xb165b1a4a184a164a182618265428142546182614261b6414231613021303120321082ba81b961b931b9b6a8b3a8b2a8ba98b49893a6a28642862186a894918461849864a3643264549386436543814361433120
private theorem box30204_8_gram11_checked : box30204_8_gram11.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box30204_8_gram11_run (by decide +kernel)

def box30204_8_gram9 : Tree 12 := .split 100 0x81b9918481432143312081b9918481432143312081b9918481432143312081b9918481432143312081b991843264814321433120428632642143312082bab2a84286326421438230312082ba21bab2a842863264a164a19361438230312082ba21bab2a84286326495b3a19380438230312082ba21bab2a842863264a16480a3a063406360724072823082bab3a8b2a897a674a64286ba94b394618476a380a34263a0636072823082ba81b9b4a8ba98b49832a793a6a8949864a364536432648643764395438043 3 4 (73901054390861) box30204_8_gram10 box30204_8_gram11
private theorem box30204_8_gram9_checked : box30204_8_gram9.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box30204_8_gram9_run box30204_8_gram9_left_eq box30204_8_gram9_right_eq box30204_8_gram10_checked box30204_8_gram11_checked

def box30204_8_gram5 : Tree 12 := .split 0 0x0 3 4 (66674819029583) box30204_8_gram6 box30204_8_gram9
private theorem box30204_8_gram5_checked : box30204_8_gram5.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_8_gram5_run box30204_8_gram5_left_eq box30204_8_gram5_right_eq box30204_8_gram6_checked box30204_8_gram9_checked

def box30204_8_gram1 : Tree 12 := .split 1 0xa394 3 4 (52222348307027) box30204_8_gram2 box30204_8_gram5
private theorem box30204_8_gram1_checked : box30204_8_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_8_gram1_run box30204_8_gram1_left_eq box30204_8_gram1_right_eq box30204_8_gram2_checked box30204_8_gram5_checked

private def box30204_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364))).map Grid.toRows)
private def box30204_8_gram12_run0 : Option (Grid 12) := box30204_8_gram12_run0Rows.map Grid.ofRows
private theorem box30204_8_gram12_run0_eq : (box30204_8_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364)) = box30204_8_gram12_run0 := by decide +kernel

private theorem box30204_8_gram12_run : box30204_8_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364) = box30204_8_gram12_run0 :=
  box30204_8_gram12_run0_eq

private def box30204_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram12_run0 0 0 3 4 (110032231197253) false).map Grid.toRows)
private def box30204_8_gram12_left : Option (Grid 12) := box30204_8_gram12_leftRows.map Grid.ofRows
private theorem box30204_8_gram12_left_eq : splitChild? row30204Orientation.signs box30204_8_gram12_run0 0 0 3 4 (110032231197253) false = box30204_8_gram12_left := by decide +kernel

private def box30204_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram12_run0 0 0 3 4 (110032231197253) true).map Grid.toRows)
private def box30204_8_gram12_right : Option (Grid 12) := box30204_8_gram12_rightRows.map Grid.ofRows
private theorem box30204_8_gram12_right_eq : splitChild? row30204Orientation.signs box30204_8_gram12_run0 0 0 3 4 (110032231197253) true = box30204_8_gram12_right := by decide +kernel

private def box30204_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram12_left.bind (run row30204Orientation.signs 15 0x312082bab2a3426321536072b3a832a7a8949864a3643264864376439543))).map Grid.toRows)
private def box30204_8_gram13_run0 : Option (Grid 12) := box30204_8_gram13_run0Rows.map Grid.ofRows
private theorem box30204_8_gram13_run0_eq : (box30204_8_gram12_left.bind (run row30204Orientation.signs 15 0x312082bab2a3426321536072b3a832a7a8949864a3643264864376439543)) = box30204_8_gram13_run0 := by decide +kernel

private theorem box30204_8_gram13_run : box30204_8_gram12_left.bind (run row30204Orientation.signs 15 0x312082bab2a3426321536072b3a832a7a8949864a3643264864376439543) = box30204_8_gram13_run0 :=
  box30204_8_gram13_run0_eq

private def box30204_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram13_run0 0 0 3 4 (95579760474696) false).map Grid.toRows)
private def box30204_8_gram13_left : Option (Grid 12) := box30204_8_gram13_leftRows.map Grid.ofRows
private theorem box30204_8_gram13_left_eq : splitChild? row30204Orientation.signs box30204_8_gram13_run0 0 0 3 4 (95579760474696) false = box30204_8_gram13_left := by decide +kernel

private def box30204_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_8_gram13_run0 0 0 3 4 (95579760474696) true).map Grid.toRows)
private def box30204_8_gram13_right : Option (Grid 12) := box30204_8_gram13_rightRows.map Grid.ofRows
private theorem box30204_8_gram13_right_eq : splitChild? row30204Orientation.signs box30204_8_gram13_run0 0 0 3 4 (95579760474696) true = box30204_8_gram13_right := by decide +kernel

private def box30204_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram13_left.bind (run row30204Orientation.signs 32 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a2864286218661b4ba94b6949184326495b387a376a382a381436143312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a89487949864a364326474938263864365432143))).map Grid.toRows)
private def box30204_8_gram14_run0 : Option (Grid 12) := box30204_8_gram14_run0Rows.map Grid.ofRows
private theorem box30204_8_gram14_run0_eq : (box30204_8_gram13_left.bind (run row30204Orientation.signs 32 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a2864286218661b4ba94b6949184326495b387a376a382a381436143312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a89487949864a364326474938263864365432143)) = box30204_8_gram14_run0 := by decide +kernel

private def box30204_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram14_run0.bind (run row30204Orientation.signs 32 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a28642862186))).map Grid.toRows)
private def box30204_8_gram14_run32 : Option (Grid 12) := box30204_8_gram14_run32Rows.map Grid.ofRows
private theorem box30204_8_gram14_run32_eq : (box30204_8_gram14_run0.bind (run row30204Orientation.signs 32 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a28642862186)) = box30204_8_gram14_run32 := by decide +kernel

private def box30204_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram14_run32.bind (run row30204Orientation.signs 10 0x615454b3614243b1b39153914261543142316130))).map Grid.toRows)
private def box30204_8_gram14_run64 : Option (Grid 12) := box30204_8_gram14_run64Rows.map Grid.ofRows
private theorem box30204_8_gram14_run64_eq : (box30204_8_gram14_run32.bind (run row30204Orientation.signs 10 0x615454b3614243b1b39153914261543142316130)) = box30204_8_gram14_run64 := by decide +kernel

private theorem box30204_8_gram14_run : box30204_8_gram13_left.bind (run row30204Orientation.signs 74 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a2864286218661b4ba94b6949184326495b387a376a382a381436143312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a89487949864a364326474938263864365432143) = box30204_8_gram14_run64 :=
  run_from_eq row30204Orientation.signs 32 42 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a2864286218661b4ba94b6949184326495b387a376a382a381436143312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a89487949864a364326474938263864365432143 box30204_8_gram14_run0_eq (run_from_eq row30204Orientation.signs 32 10 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a28642862186 box30204_8_gram14_run32_eq (box30204_8_gram14_run64_eq))

def box30204_8_gram14 : Tree 12 := .close 74 0x615454b3614243b1b391539142615431423161302130312031b9b3a8b49842862186619591a4a89498643264a16495b3a19386736543814361432130312082ba81b931b9b3a8b2a8539754b697a6a2864286218661b4ba94b6949184326495b387a376a382a381436143312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a89487949864a364326474938263864365432143
private theorem box30204_8_gram14_checked : box30204_8_gram14.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box30204_8_gram14_run (by decide +kernel)

private def box30204_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram13_right.bind (run row30204Orientation.signs 32 0x218621b56195b164816495b3615265425461423161302130312082ba61b931b9b6a8b3a8b2a8ba98b49832a74286a8949864a364936453648264326454638263426386436543))).map Grid.toRows)
private def box30204_8_gram15_run0 : Option (Grid 12) := box30204_8_gram15_run0Rows.map Grid.ofRows
private theorem box30204_8_gram15_run0_eq : (box30204_8_gram13_right.bind (run row30204Orientation.signs 32 0x218621b56195b164816495b3615265425461423161302130312082ba61b931b9b6a8b3a8b2a8ba98b49832a74286a8949864a364936453648264326454638263426386436543)) = box30204_8_gram15_run0 := by decide +kernel

private def box30204_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram15_run0.bind (run row30204Orientation.signs 3 0x218621b56195))).map Grid.toRows)
private def box30204_8_gram15_run32 : Option (Grid 12) := box30204_8_gram15_run32Rows.map Grid.ofRows
private theorem box30204_8_gram15_run32_eq : (box30204_8_gram15_run0.bind (run row30204Orientation.signs 3 0x218621b56195)) = box30204_8_gram15_run32 := by decide +kernel

private theorem box30204_8_gram15_run : box30204_8_gram13_right.bind (run row30204Orientation.signs 35 0x218621b56195b164816495b3615265425461423161302130312082ba61b931b9b6a8b3a8b2a8ba98b49832a74286a8949864a364936453648264326454638263426386436543) = box30204_8_gram15_run32 :=
  run_from_eq row30204Orientation.signs 32 3 0x218621b56195b164816495b3615265425461423161302130312082ba61b931b9b6a8b3a8b2a8ba98b49832a74286a8949864a364936453648264326454638263426386436543 box30204_8_gram15_run0_eq (box30204_8_gram15_run32_eq)

def box30204_8_gram15 : Tree 12 := .close 35 0x218621b56195b164816495b3615265425461423161302130312082ba61b931b9b6a8b3a8b2a8ba98b49832a74286a8949864a364936453648264326454638263426386436543
private theorem box30204_8_gram15_checked : box30204_8_gram15.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box30204_8_gram15_run (by decide +kernel)

def box30204_8_gram13 : Tree 12 := .split 15 0x312082bab2a3426321536072b3a832a7a8949864a3643264864376439543 3 4 (95579760474696) box30204_8_gram14 box30204_8_gram15
private theorem box30204_8_gram13_checked : box30204_8_gram13.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box30204_8_gram13_run box30204_8_gram13_left_eq box30204_8_gram13_right_eq box30204_8_gram14_checked box30204_8_gram15_checked

private def box30204_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_8_gram12_right.bind (run row30204Orientation.signs 14 0x657353b9b3a853a793a6a376a5649564a36476547493546376436543))).map Grid.toRows)
private def box30204_8_gram16_run0 : Option (Grid 12) := box30204_8_gram16_run0Rows.map Grid.ofRows
private theorem box30204_8_gram16_run0_eq : (box30204_8_gram12_right.bind (run row30204Orientation.signs 14 0x657353b9b3a853a793a6a376a5649564a36476547493546376436543)) = box30204_8_gram16_run0 := by decide +kernel

private theorem box30204_8_gram16_run : box30204_8_gram12_right.bind (run row30204Orientation.signs 14 0x657353b9b3a853a793a6a376a5649564a36476547493546376436543) = box30204_8_gram16_run0 :=
  box30204_8_gram16_run0_eq

def box30204_8_gram16 : Tree 12 := .close 14 0x657353b9b3a853a793a6a376a5649564a36476547493546376436543
private theorem box30204_8_gram16_checked : box30204_8_gram16.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box30204_8_gram16_run (by decide +kernel)

def box30204_8_gram12 : Tree 12 := .split 2 0xb3845364 3 4 (110032231197253) box30204_8_gram13 box30204_8_gram16
private theorem box30204_8_gram12_checked : box30204_8_gram12.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_8_gram12_run box30204_8_gram12_left_eq box30204_8_gram12_right_eq box30204_8_gram13_checked box30204_8_gram16_checked

def box30204_8_gram0 : Tree 12 := .split 9 0xb4a8a8949864a397439798a682a642a66194 3 4 (81127289752140) box30204_8_gram1 box30204_8_gram12
private theorem box30204_8_gram0_checked : box30204_8_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_8_start = true :=
  Tree.checkToFrom_split_eq box30204_8_gram0_run box30204_8_gram0_left_eq box30204_8_gram0_right_eq box30204_8_gram1_checked box30204_8_gram12_checked

def box30204_8 : CoherenceTree 12 := .box box30204_8_gram0

theorem box30204_8_checked : box30204_8.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30204_8_gram0)
    box30204_8_start_eq box30204_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
