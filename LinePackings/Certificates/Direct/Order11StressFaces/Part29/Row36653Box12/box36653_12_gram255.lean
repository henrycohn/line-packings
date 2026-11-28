module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram254_left.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_12_gram255_run0 : Option (Grid 11) := box36653_12_gram255_run0Rows.map Grid.ofRows
private theorem box36653_12_gram255_run0_eq : (box36653_12_gram254_left.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_12_gram255_run0 := by decide +kernel

private theorem box36653_12_gram255_run : box36653_12_gram254_left.bind (run row36653Orientation.signs 2 0x42512150) = box36653_12_gram255_run0 :=
  box36653_12_gram255_run0_eq

private def box36653_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram255_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram255_left : Option (Grid 11) := box36653_12_gram255_leftRows.map Grid.ofRows
private theorem box36653_12_gram255_left_eq : splitChild? row36653Orientation.signs box36653_12_gram255_run0 0 0 0 8 (75534551577465) false = box36653_12_gram255_left := by decide +kernel

private def box36653_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram255_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram255_right : Option (Grid 11) := box36653_12_gram255_rightRows.map Grid.ofRows
private theorem box36653_12_gram255_right_eq : splitChild? row36653Orientation.signs box36653_12_gram255_run0 0 0 0 8 (75534551577465) true = box36653_12_gram255_right := by decide +kernel

private theorem box36653_12_gram256_run : box36653_12_gram255_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram255_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram255_left

private def box36653_12_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram255_left 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram256_left : Option (Grid 11) := box36653_12_gram256_leftRows.map Grid.ofRows
private theorem box36653_12_gram256_left_eq : splitChild? row36653Orientation.signs box36653_12_gram255_left 0 0 5 8 (-125243122861796) false = box36653_12_gram256_left := by decide +kernel

private def box36653_12_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram255_left 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram256_right : Option (Grid 11) := box36653_12_gram256_rightRows.map Grid.ofRows
private theorem box36653_12_gram256_right_eq : splitChild? row36653Orientation.signs box36653_12_gram255_left 0 0 5 8 (-125243122861796) true = box36653_12_gram256_right := by decide +kernel

private def box36653_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram256_left.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_12_gram257_run0 : Option (Grid 11) := box36653_12_gram257_run0Rows.map Grid.ofRows
private theorem box36653_12_gram257_run0_eq : (box36653_12_gram256_left.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_12_gram257_run0 := by decide +kernel

private theorem box36653_12_gram257_run : box36653_12_gram256_left.bind (run row36653Orientation.signs 1 0x65a8) = box36653_12_gram257_run0 :=
  box36653_12_gram257_run0_eq

private def box36653_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram257_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram257_left : Option (Grid 11) := box36653_12_gram257_leftRows.map Grid.ofRows
private theorem box36653_12_gram257_left_eq : splitChild? row36653Orientation.signs box36653_12_gram257_run0 0 0 0 5 (162524551325042) false = box36653_12_gram257_left := by decide +kernel

private def box36653_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram257_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram257_right : Option (Grid 11) := box36653_12_gram257_rightRows.map Grid.ofRows
private theorem box36653_12_gram257_right_eq : splitChild? row36653Orientation.signs box36653_12_gram257_run0 0 0 0 5 (162524551325042) true = box36653_12_gram257_right := by decide +kernel

private def box36653_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram257_left.bind (run row36653Orientation.signs 8 0x618460524051548065206120605281502150))).map Grid.toRows)
private def box36653_12_gram258_run0 : Option (Grid 11) := box36653_12_gram258_run0Rows.map Grid.ofRows
private theorem box36653_12_gram258_run0_eq : (box36653_12_gram257_left.bind (run row36653Orientation.signs 8 0x618460524051548065206120605281502150)) = box36653_12_gram258_run0 := by decide +kernel

private def box36653_12_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram258_run0.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_12_gram258_run8 : Option (Grid 11) := box36653_12_gram258_run8Rows.map Grid.ofRows
private theorem box36653_12_gram258_run8_eq : (box36653_12_gram258_run0.bind (run row36653Orientation.signs 1 0x6184)) = box36653_12_gram258_run8 := by decide +kernel

private theorem box36653_12_gram258_run : box36653_12_gram257_left.bind (run row36653Orientation.signs 9 0x618460524051548065206120605281502150) = box36653_12_gram258_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x618460524051548065206120605281502150 box36653_12_gram258_run0_eq (box36653_12_gram258_run8_eq)

private def box36653_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram258_run8 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram258_left : Option (Grid 11) := box36653_12_gram258_leftRows.map Grid.ofRows
private theorem box36653_12_gram258_left_eq : splitChild? row36653Orientation.signs box36653_12_gram258_run8 0 0 0 8 (63107408756382) false = box36653_12_gram258_left := by decide +kernel

private def box36653_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram258_run8 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram258_right : Option (Grid 11) := box36653_12_gram258_rightRows.map Grid.ofRows
private theorem box36653_12_gram258_right_eq : splitChild? row36653Orientation.signs box36653_12_gram258_run8 0 0 0 8 (63107408756382) true = box36653_12_gram258_right := by decide +kernel

private def box36653_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram258_left.bind (run row36653Orientation.signs 8 0x632131808160321021866184643143806180318082508150))).map Grid.toRows)
private def box36653_12_gram259_run0 : Option (Grid 11) := box36653_12_gram259_run0Rows.map Grid.ofRows
private theorem box36653_12_gram259_run0_eq : (box36653_12_gram258_left.bind (run row36653Orientation.signs 8 0x632131808160321021866184643143806180318082508150)) = box36653_12_gram259_run0 := by decide +kernel

private def box36653_12_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram259_run0.bind (run row36653Orientation.signs 4 0x6321318081603210))).map Grid.toRows)
private def box36653_12_gram259_run8 : Option (Grid 11) := box36653_12_gram259_run8Rows.map Grid.ofRows
private theorem box36653_12_gram259_run8_eq : (box36653_12_gram259_run0.bind (run row36653Orientation.signs 4 0x6321318081603210)) = box36653_12_gram259_run8 := by decide +kernel

private theorem box36653_12_gram259_run : box36653_12_gram258_left.bind (run row36653Orientation.signs 12 0x632131808160321021866184643143806180318082508150) = box36653_12_gram259_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x632131808160321021866184643143806180318082508150 box36653_12_gram259_run0_eq (box36653_12_gram259_run8_eq)

def box36653_12_gram259 : Tree 11 := .close 12 0x632131808160321021866184643143806180318082508150
private theorem box36653_12_gram259_checked : box36653_12_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram258_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram259_run (by decide +kernel)

private def box36653_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram258_right.bind (run row36653Orientation.signs 8 0x1084816240526132326142514051542154808210321042866184405164314231548043806180318082508150))).map Grid.toRows)
private def box36653_12_gram260_run0 : Option (Grid 11) := box36653_12_gram260_run0Rows.map Grid.ofRows
private theorem box36653_12_gram260_run0_eq : (box36653_12_gram258_right.bind (run row36653Orientation.signs 8 0x1084816240526132326142514051542154808210321042866184405164314231548043806180318082508150)) = box36653_12_gram260_run0 := by decide +kernel

private def box36653_12_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram260_run0.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515421548082103210428661844051))).map Grid.toRows)
private def box36653_12_gram260_run8 : Option (Grid 11) := box36653_12_gram260_run8Rows.map Grid.ofRows
private theorem box36653_12_gram260_run8_eq : (box36653_12_gram260_run0.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515421548082103210428661844051)) = box36653_12_gram260_run8 := by decide +kernel

private def box36653_12_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram260_run8.bind (run row36653Orientation.signs 6 0x108481624052613232614251))).map Grid.toRows)
private def box36653_12_gram260_run16 : Option (Grid 11) := box36653_12_gram260_run16Rows.map Grid.ofRows
private theorem box36653_12_gram260_run16_eq : (box36653_12_gram260_run8.bind (run row36653Orientation.signs 6 0x108481624052613232614251)) = box36653_12_gram260_run16 := by decide +kernel

private theorem box36653_12_gram260_run : box36653_12_gram258_right.bind (run row36653Orientation.signs 22 0x1084816240526132326142514051542154808210321042866184405164314231548043806180318082508150) = box36653_12_gram260_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x1084816240526132326142514051542154808210321042866184405164314231548043806180318082508150 box36653_12_gram260_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x10848162405261323261425140515421548082103210428661844051 box36653_12_gram260_run8_eq (box36653_12_gram260_run16_eq))

def box36653_12_gram260 : Tree 11 := .close 22 0x1084816240526132326142514051542154808210321042866184405164314231548043806180318082508150
private theorem box36653_12_gram260_checked : box36653_12_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram258_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram260_run (by decide +kernel)

def box36653_12_gram258 : Tree 11 := .split 9 0x618460524051548065206120605281502150 0 8 (63107408756382) box36653_12_gram259 box36653_12_gram260
private theorem box36653_12_gram258_checked : box36653_12_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram257_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram258_run box36653_12_gram258_left_eq box36653_12_gram258_right_eq box36653_12_gram259_checked box36653_12_gram260_checked

private def box36653_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram257_right.bind (run row36653Orientation.signs 8 0x405154806120605240515480652064a8a685605265206184605281502150))).map Grid.toRows)
private def box36653_12_gram261_run0 : Option (Grid 11) := box36653_12_gram261_run0Rows.map Grid.ofRows
private theorem box36653_12_gram261_run0_eq : (box36653_12_gram257_right.bind (run row36653Orientation.signs 8 0x405154806120605240515480652064a8a685605265206184605281502150)) = box36653_12_gram261_run0 := by decide +kernel

private def box36653_12_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram261_run0.bind (run row36653Orientation.signs 7 0x4051548061206052405154806520))).map Grid.toRows)
private def box36653_12_gram261_run8 : Option (Grid 11) := box36653_12_gram261_run8Rows.map Grid.ofRows
private theorem box36653_12_gram261_run8_eq : (box36653_12_gram261_run0.bind (run row36653Orientation.signs 7 0x4051548061206052405154806520)) = box36653_12_gram261_run8 := by decide +kernel

private theorem box36653_12_gram261_run : box36653_12_gram257_right.bind (run row36653Orientation.signs 15 0x405154806120605240515480652064a8a685605265206184605281502150) = box36653_12_gram261_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x405154806120605240515480652064a8a685605265206184605281502150 box36653_12_gram261_run0_eq (box36653_12_gram261_run8_eq)

private def box36653_12_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram261_run8 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram261_left : Option (Grid 11) := box36653_12_gram261_leftRows.map Grid.ofRows
private theorem box36653_12_gram261_left_eq : splitChild? row36653Orientation.signs box36653_12_gram261_run8 0 0 0 8 (63107408756382) false = box36653_12_gram261_left := by decide +kernel

private def box36653_12_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram261_run8 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram261_right : Option (Grid 11) := box36653_12_gram261_rightRows.map Grid.ofRows
private theorem box36653_12_gram261_right_eq : splitChild? row36653Orientation.signs box36653_12_gram261_run8 0 0 0 8 (63107408756382) true = box36653_12_gram261_right := by decide +kernel

private def box36653_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram261_left.bind (run row36653Orientation.signs 8 0x108661848162605265106184643143806180318082508150))).map Grid.toRows)
private def box36653_12_gram262_run0 : Option (Grid 11) := box36653_12_gram262_run0Rows.map Grid.ofRows
private theorem box36653_12_gram262_run0_eq : (box36653_12_gram261_left.bind (run row36653Orientation.signs 8 0x108661848162605265106184643143806180318082508150)) = box36653_12_gram262_run0 := by decide +kernel

private def box36653_12_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram262_run0.bind (run row36653Orientation.signs 4 0x1086618481626052))).map Grid.toRows)
private def box36653_12_gram262_run8 : Option (Grid 11) := box36653_12_gram262_run8Rows.map Grid.ofRows
private theorem box36653_12_gram262_run8_eq : (box36653_12_gram262_run0.bind (run row36653Orientation.signs 4 0x1086618481626052)) = box36653_12_gram262_run8 := by decide +kernel

private theorem box36653_12_gram262_run : box36653_12_gram261_left.bind (run row36653Orientation.signs 12 0x108661848162605265106184643143806180318082508150) = box36653_12_gram262_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x108661848162605265106184643143806180318082508150 box36653_12_gram262_run0_eq (box36653_12_gram262_run8_eq)

def box36653_12_gram262 : Tree 11 := .close 12 0x108661848162605265106184643143806180318082508150
private theorem box36653_12_gram262_checked : box36653_12_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram261_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram262_run (by decide +kernel)

private def box36653_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram261_right.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a2854085618440516431548053804380318082508150))).map Grid.toRows)
private def box36653_12_gram263_run0 : Option (Grid 11) := box36653_12_gram263_run0Rows.map Grid.ofRows
private theorem box36653_12_gram263_run0_eq : (box36653_12_gram261_right.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a2854085618440516431548053804380318082508150)) = box36653_12_gram263_run0 := by decide +kernel

private def box36653_12_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram263_run0.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a28540856184))).map Grid.toRows)
private def box36653_12_gram263_run8 : Option (Grid 11) := box36653_12_gram263_run8Rows.map Grid.ofRows
private theorem box36653_12_gram263_run8_eq : (box36653_12_gram263_run0.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a28540856184)) = box36653_12_gram263_run8 := by decide +kernel

private def box36653_12_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram263_run8.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a342405164315480))).map Grid.toRows)
private def box36653_12_gram263_run16 : Option (Grid 11) := box36653_12_gram263_run16Rows.map Grid.ofRows
private theorem box36653_12_gram263_run16_eq : (box36653_12_gram263_run8.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a342405164315480)) = box36653_12_gram263_run16 := by decide +kernel

private def box36653_12_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram263_run16.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a842864086))).map Grid.toRows)
private def box36653_12_gram263_run24 : Option (Grid 11) := box36653_12_gram263_run24Rows.map Grid.ofRows
private theorem box36653_12_gram263_run24_eq : (box36653_12_gram263_run16.bind (run row36653Orientation.signs 8 0x8064605240524051653164803180814065205410421053a842864086)) = box36653_12_gram263_run24 := by decide +kernel

private def box36653_12_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram263_run24.bind (run row36653Orientation.signs 6 0x806460524052405165316480))).map Grid.toRows)
private def box36653_12_gram263_run32 : Option (Grid 11) := box36653_12_gram263_run32Rows.map Grid.ofRows
private theorem box36653_12_gram263_run32_eq : (box36653_12_gram263_run24.bind (run row36653Orientation.signs 6 0x806460524052405165316480)) = box36653_12_gram263_run32 := by decide +kernel

private theorem box36653_12_gram263_run : box36653_12_gram261_right.bind (run row36653Orientation.signs 38 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a2854085618440516431548053804380318082508150) = box36653_12_gram263_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a2854085618440516431548053804380318082508150 box36653_12_gram263_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a28540856184 box36653_12_gram263_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a342405164315480 box36653_12_gram263_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x8064605240524051653164803180814065205410421053a842864086 box36653_12_gram263_run24_eq (box36653_12_gram263_run32_eq))))

def box36653_12_gram263 : Tree 11 := .close 38 0x8064605240524051653164803180814065205410421053a84286408661846084a3544052a34240516431548043805310821042104286a2854085618440516431548053804380318082508150
private theorem box36653_12_gram263_checked : box36653_12_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram261_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram263_run (by decide +kernel)

def box36653_12_gram261 : Tree 11 := .split 15 0x405154806120605240515480652064a8a685605265206184605281502150 0 8 (63107408756382) box36653_12_gram262 box36653_12_gram263
private theorem box36653_12_gram261_checked : box36653_12_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram257_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram261_run box36653_12_gram261_left_eq box36653_12_gram261_right_eq box36653_12_gram262_checked box36653_12_gram263_checked

def box36653_12_gram257 : Tree 11 := .split 1 0x65a8 0 5 (162524551325042) box36653_12_gram258 box36653_12_gram261
private theorem box36653_12_gram257_checked : box36653_12_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram256_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram257_run box36653_12_gram257_left_eq box36653_12_gram257_right_eq box36653_12_gram258_checked box36653_12_gram261_checked

private def box36653_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram256_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_12_gram264_run0 : Option (Grid 11) := box36653_12_gram264_run0Rows.map Grid.ofRows
private theorem box36653_12_gram264_run0_eq : (box36653_12_gram256_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_12_gram264_run0 := by decide +kernel

private theorem box36653_12_gram264_run : box36653_12_gram256_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_12_gram264_run0 :=
  box36653_12_gram264_run0_eq

private def box36653_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram264_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram264_left : Option (Grid 11) := box36653_12_gram264_leftRows.map Grid.ofRows
private theorem box36653_12_gram264_left_eq : splitChild? row36653Orientation.signs box36653_12_gram264_run0 0 0 0 5 (162524551325042) false = box36653_12_gram264_left := by decide +kernel

private def box36653_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram264_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram264_right : Option (Grid 11) := box36653_12_gram264_rightRows.map Grid.ofRows
private theorem box36653_12_gram264_right_eq : splitChild? row36653Orientation.signs box36653_12_gram264_run0 0 0 0 5 (162524551325042) true = box36653_12_gram264_right := by decide +kernel

private def box36653_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram264_left.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210a685a0856582a0523180825081502150))).map Grid.toRows)
private def box36653_12_gram265_run0 : Option (Grid 11) := box36653_12_gram265_run0Rows.map Grid.ofRows
private theorem box36653_12_gram265_run0_eq : (box36653_12_gram264_left.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210a685a0856582a0523180825081502150)) = box36653_12_gram265_run0 := by decide +kernel

private def box36653_12_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram265_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210))).map Grid.toRows)
private def box36653_12_gram265_run8 : Option (Grid 11) := box36653_12_gram265_run8Rows.map Grid.ofRows
private theorem box36653_12_gram265_run8_eq : (box36653_12_gram265_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210)) = box36653_12_gram265_run8 := by decide +kernel

private def box36653_12_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram265_run8.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a36561846532))).map Grid.toRows)
private def box36653_12_gram265_run16 : Option (Grid 11) := box36653_12_gram265_run16Rows.map Grid.ofRows
private theorem box36653_12_gram265_run16_eq : (box36653_12_gram265_run8.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a36561846532)) = box36653_12_gram265_run16 := by decide +kernel

private def box36653_12_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram265_run16.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a083))).map Grid.toRows)
private def box36653_12_gram265_run24 : Option (Grid 11) := box36653_12_gram265_run24Rows.map Grid.ofRows
private theorem box36653_12_gram265_run24_eq : (box36653_12_gram265_run16.bind (run row36653Orientation.signs 8 0xa853a3805380a360853053a880a5a365a083)) = box36653_12_gram265_run24 := by decide +kernel

private def box36653_12_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram265_run24.bind (run row36653Orientation.signs 1 0xa853))).map Grid.toRows)
private def box36653_12_gram265_run32 : Option (Grid 11) := box36653_12_gram265_run32Rows.map Grid.ofRows
private theorem box36653_12_gram265_run32_eq : (box36653_12_gram265_run24.bind (run row36653Orientation.signs 1 0xa853)) = box36653_12_gram265_run32 := by decide +kernel

private theorem box36653_12_gram265_run : box36653_12_gram264_left.bind (run row36653Orientation.signs 33 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210a685a0856582a0523180825081502150) = box36653_12_gram265_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210a685a0856582a0523180825081502150 box36653_12_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 17 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210 box36653_12_gram265_run8_eq (run_from_eq row36653Orientation.signs 8 9 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a36561846532 box36653_12_gram265_run16_eq (run_from_eq row36653Orientation.signs 8 1 0xa853a3805380a360853053a880a5a365a083 box36653_12_gram265_run24_eq (box36653_12_gram265_run32_eq))))

def box36653_12_gram265 : Tree 11 := .close 33 0xa853a3805380a360853053a880a5a365a08365326032326153a8a685a3656184653264a053a8a083a3506120538053103210a685a0856582a0523180825081502150
private theorem box36653_12_gram265_checked : box36653_12_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram264_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram265_run (by decide +kernel)

private def box36653_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram264_right.bind (run row36653Orientation.signs 8 0xa3506120a085a05253805310a2853180825081502150))).map Grid.toRows)
private def box36653_12_gram266_run0 : Option (Grid 11) := box36653_12_gram266_run0Rows.map Grid.ofRows
private theorem box36653_12_gram266_run0_eq : (box36653_12_gram264_right.bind (run row36653Orientation.signs 8 0xa3506120a085a05253805310a2853180825081502150)) = box36653_12_gram266_run0 := by decide +kernel

private def box36653_12_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram266_run0.bind (run row36653Orientation.signs 3 0xa3506120a085))).map Grid.toRows)
private def box36653_12_gram266_run8 : Option (Grid 11) := box36653_12_gram266_run8Rows.map Grid.ofRows
private theorem box36653_12_gram266_run8_eq : (box36653_12_gram266_run0.bind (run row36653Orientation.signs 3 0xa3506120a085)) = box36653_12_gram266_run8 := by decide +kernel

private theorem box36653_12_gram266_run : box36653_12_gram264_right.bind (run row36653Orientation.signs 11 0xa3506120a085a05253805310a2853180825081502150) = box36653_12_gram266_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa3506120a085a05253805310a2853180825081502150 box36653_12_gram266_run0_eq (box36653_12_gram266_run8_eq)

private def box36653_12_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram266_run8 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram266_left : Option (Grid 11) := box36653_12_gram266_leftRows.map Grid.ofRows
private theorem box36653_12_gram266_left_eq : splitChild? row36653Orientation.signs box36653_12_gram266_run8 0 0 0 8 (63107408756382) false = box36653_12_gram266_left := by decide +kernel

private def box36653_12_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram266_run8 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram266_right : Option (Grid 11) := box36653_12_gram266_rightRows.map Grid.ofRows
private theorem box36653_12_gram266_right_eq : splitChild? row36653Orientation.signs box36653_12_gram266_run8 0 0 0 8 (63107408756382) true = box36653_12_gram266_right := by decide +kernel

private def box36653_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram266_left.bind (run row36653Orientation.signs 8 0x618481626132326164a03210a6856184a08364536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram267_run0 : Option (Grid 11) := box36653_12_gram267_run0Rows.map Grid.ofRows
private theorem box36653_12_gram267_run0_eq : (box36653_12_gram266_left.bind (run row36653Orientation.signs 8 0x618481626132326164a03210a6856184a08364536582408153804380318082508150)) = box36653_12_gram267_run0 := by decide +kernel

private def box36653_12_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram267_run0.bind (run row36653Orientation.signs 8 0x618481626132326164a03210a6856184a083))).map Grid.toRows)
private def box36653_12_gram267_run8 : Option (Grid 11) := box36653_12_gram267_run8Rows.map Grid.ofRows
private theorem box36653_12_gram267_run8_eq : (box36653_12_gram267_run0.bind (run row36653Orientation.signs 8 0x618481626132326164a03210a6856184a083)) = box36653_12_gram267_run8 := by decide +kernel

private def box36653_12_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram267_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_12_gram267_run16 : Option (Grid 11) := box36653_12_gram267_run16Rows.map Grid.ofRows
private theorem box36653_12_gram267_run16_eq : (box36653_12_gram267_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_12_gram267_run16 := by decide +kernel

private theorem box36653_12_gram267_run : box36653_12_gram266_left.bind (run row36653Orientation.signs 17 0x618481626132326164a03210a6856184a08364536582408153804380318082508150) = box36653_12_gram267_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x618481626132326164a03210a6856184a08364536582408153804380318082508150 box36653_12_gram267_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x618481626132326164a03210a6856184a083 box36653_12_gram267_run8_eq (box36653_12_gram267_run16_eq))

def box36653_12_gram267 : Tree 11 := .close 17 0x618481626132326164a03210a6856184a08364536582408153804380318082508150
private theorem box36653_12_gram267_checked : box36653_12_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram266_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram267_run (by decide +kernel)

private def box36653_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram266_right.bind (run row36653Orientation.signs 8 0x6321318032102186618481626132326164a03210a6856184a083645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_12_gram268_run0 : Option (Grid 11) := box36653_12_gram268_run0Rows.map Grid.ofRows
private theorem box36653_12_gram268_run0_eq : (box36653_12_gram266_right.bind (run row36653Orientation.signs 8 0x6321318032102186618481626132326164a03210a6856184a083645365824081548053804380318082508150)) = box36653_12_gram268_run0 := by decide +kernel

private def box36653_12_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram268_run0.bind (run row36653Orientation.signs 8 0x6321318032102186618481626132326164a03210a6856184a0836453))).map Grid.toRows)
private def box36653_12_gram268_run8 : Option (Grid 11) := box36653_12_gram268_run8Rows.map Grid.ofRows
private theorem box36653_12_gram268_run8_eq : (box36653_12_gram268_run0.bind (run row36653Orientation.signs 8 0x6321318032102186618481626132326164a03210a6856184a0836453)) = box36653_12_gram268_run8 := by decide +kernel

private def box36653_12_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram268_run8.bind (run row36653Orientation.signs 6 0x632131803210218661848162))).map Grid.toRows)
private def box36653_12_gram268_run16 : Option (Grid 11) := box36653_12_gram268_run16Rows.map Grid.ofRows
private theorem box36653_12_gram268_run16_eq : (box36653_12_gram268_run8.bind (run row36653Orientation.signs 6 0x632131803210218661848162)) = box36653_12_gram268_run16 := by decide +kernel

private theorem box36653_12_gram268_run : box36653_12_gram266_right.bind (run row36653Orientation.signs 22 0x6321318032102186618481626132326164a03210a6856184a083645365824081548053804380318082508150) = box36653_12_gram268_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6321318032102186618481626132326164a03210a6856184a083645365824081548053804380318082508150 box36653_12_gram268_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x6321318032102186618481626132326164a03210a6856184a0836453 box36653_12_gram268_run8_eq (box36653_12_gram268_run16_eq))

def box36653_12_gram268 : Tree 11 := .close 22 0x6321318032102186618481626132326164a03210a6856184a083645365824081548053804380318082508150
private theorem box36653_12_gram268_checked : box36653_12_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram266_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram268_run (by decide +kernel)

def box36653_12_gram266 : Tree 11 := .split 11 0xa3506120a085a05253805310a2853180825081502150 0 8 (63107408756382) box36653_12_gram267 box36653_12_gram268
private theorem box36653_12_gram266_checked : box36653_12_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram264_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram266_run box36653_12_gram266_left_eq box36653_12_gram266_right_eq box36653_12_gram267_checked box36653_12_gram268_checked

def box36653_12_gram264 : Tree 11 := .split 2 0xa2858250 0 5 (162524551325042) box36653_12_gram265 box36653_12_gram266
private theorem box36653_12_gram264_checked : box36653_12_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram256_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram264_run box36653_12_gram264_left_eq box36653_12_gram264_right_eq box36653_12_gram265_checked box36653_12_gram266_checked

def box36653_12_gram256 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram257 box36653_12_gram264
private theorem box36653_12_gram256_checked : box36653_12_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram255_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram256_run box36653_12_gram256_left_eq box36653_12_gram256_right_eq box36653_12_gram257_checked box36653_12_gram264_checked

private theorem box36653_12_gram269_run : box36653_12_gram255_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram255_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram255_right

private def box36653_12_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram255_right 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram269_left : Option (Grid 11) := box36653_12_gram269_leftRows.map Grid.ofRows
private theorem box36653_12_gram269_left_eq : splitChild? row36653Orientation.signs box36653_12_gram255_right 0 0 5 8 (-125243122861796) false = box36653_12_gram269_left := by decide +kernel

private def box36653_12_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram255_right 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram269_right : Option (Grid 11) := box36653_12_gram269_rightRows.map Grid.ofRows
private theorem box36653_12_gram269_right_eq : splitChild? row36653Orientation.signs box36653_12_gram255_right 0 0 5 8 (-125243122861796) true = box36653_12_gram269_right := by decide +kernel

private def box36653_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram269_left.bind (run row36653Orientation.signs 8 0x60526520a08360526520a3844380a052605240515480652065a8a28540856052405165805480))).map Grid.toRows)
private def box36653_12_gram270_run0 : Option (Grid 11) := box36653_12_gram270_run0Rows.map Grid.ofRows
private theorem box36653_12_gram270_run0_eq : (box36653_12_gram269_left.bind (run row36653Orientation.signs 8 0x60526520a08360526520a3844380a052605240515480652065a8a28540856052405165805480)) = box36653_12_gram270_run0 := by decide +kernel

private def box36653_12_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram270_run0.bind (run row36653Orientation.signs 8 0x60526520a08360526520a3844380a052605240515480))).map Grid.toRows)
private def box36653_12_gram270_run8 : Option (Grid 11) := box36653_12_gram270_run8Rows.map Grid.ofRows
private theorem box36653_12_gram270_run8_eq : (box36653_12_gram270_run0.bind (run row36653Orientation.signs 8 0x60526520a08360526520a3844380a052605240515480)) = box36653_12_gram270_run8 := by decide +kernel

private def box36653_12_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram270_run8.bind (run row36653Orientation.signs 3 0x60526520a083))).map Grid.toRows)
private def box36653_12_gram270_run16 : Option (Grid 11) := box36653_12_gram270_run16Rows.map Grid.ofRows
private theorem box36653_12_gram270_run16_eq : (box36653_12_gram270_run8.bind (run row36653Orientation.signs 3 0x60526520a083)) = box36653_12_gram270_run16 := by decide +kernel

private theorem box36653_12_gram270_run : box36653_12_gram269_left.bind (run row36653Orientation.signs 19 0x60526520a08360526520a3844380a052605240515480652065a8a28540856052405165805480) = box36653_12_gram270_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x60526520a08360526520a3844380a052605240515480652065a8a28540856052405165805480 box36653_12_gram270_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x60526520a08360526520a3844380a052605240515480 box36653_12_gram270_run8_eq (box36653_12_gram270_run16_eq))

private def box36653_12_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram270_run16 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram270_left : Option (Grid 11) := box36653_12_gram270_leftRows.map Grid.ofRows
private theorem box36653_12_gram270_left_eq : splitChild? row36653Orientation.signs box36653_12_gram270_run16 0 0 0 5 (162524551325042) false = box36653_12_gram270_left := by decide +kernel

private def box36653_12_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram270_run16 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram270_right : Option (Grid 11) := box36653_12_gram270_rightRows.map Grid.ofRows
private theorem box36653_12_gram270_right_eq : splitChild? row36653Orientation.signs box36653_12_gram270_run16 0 0 0 5 (162524551325042) true = box36653_12_gram270_right := by decide +kernel

private def box36653_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram270_left.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210a685a054a05260525480815021506520))).map Grid.toRows)
private def box36653_12_gram271_run0 : Option (Grid 11) := box36653_12_gram271_run0Rows.map Grid.ofRows
private theorem box36653_12_gram271_run0_eq : (box36653_12_gram270_left.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210a685a054a05260525480815021506520)) = box36653_12_gram271_run0 := by decide +kernel

private def box36653_12_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram271_run0.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210))).map Grid.toRows)
private def box36653_12_gram271_run8 : Option (Grid 11) := box36653_12_gram271_run8Rows.map Grid.ofRows
private theorem box36653_12_gram271_run8_eq : (box36653_12_gram271_run0.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210)) = box36653_12_gram271_run8 := by decide +kernel

private def box36653_12_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram271_run8.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685))).map Grid.toRows)
private def box36653_12_gram271_run16 : Option (Grid 11) := box36653_12_gram271_run16Rows.map Grid.ofRows
private theorem box36653_12_gram271_run16_eq : (box36653_12_gram271_run8.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685)) = box36653_12_gram271_run16 := by decide +kernel

private def box36653_12_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram271_run16.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054))).map Grid.toRows)
private def box36653_12_gram271_run24 : Option (Grid 11) := box36653_12_gram271_run24Rows.map Grid.ofRows
private theorem box36653_12_gram271_run24_eq : (box36653_12_gram271_run16.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054)) = box36653_12_gram271_run24 := by decide +kernel

private def box36653_12_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram271_run24.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342))).map Grid.toRows)
private def box36653_12_gram271_run32 : Option (Grid 11) := box36653_12_gram271_run32Rows.map Grid.ofRows
private theorem box36653_12_gram271_run32_eq : (box36653_12_gram271_run24.bind (run row36653Orientation.signs 8 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342)) = box36653_12_gram271_run32 := by decide +kernel

private def box36653_12_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram271_run32.bind (run row36653Orientation.signs 7 0xa652a642654264a054a042a0a450))).map Grid.toRows)
private def box36653_12_gram271_run40 : Option (Grid 11) := box36653_12_gram271_run40Rows.map Grid.ofRows
private theorem box36653_12_gram271_run40_eq : (box36653_12_gram271_run32.bind (run row36653Orientation.signs 7 0xa652a642654264a054a042a0a450)) = box36653_12_gram271_run40 := by decide +kernel

private theorem box36653_12_gram271_run : box36653_12_gram270_left.bind (run row36653Orientation.signs 47 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210a685a054a05260525480815021506520) = box36653_12_gram271_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210a685a054a05260525480815021506520 box36653_12_gram271_run0_eq (run_from_eq row36653Orientation.signs 8 31 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210 box36653_12_gram271_run8_eq (run_from_eq row36653Orientation.signs 8 23 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685 box36653_12_gram271_run16_eq (run_from_eq row36653Orientation.signs 8 15 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054 box36653_12_gram271_run24_eq (run_from_eq row36653Orientation.signs 8 7 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342 box36653_12_gram271_run32_eq (box36653_12_gram271_run40_eq)))))

def box36653_12_gram271 : Tree 11 := .close 47 0xa652a642654264a054a042a0a450a250652054106084a254a08340a2a342a05143803260a250a1204286a154a054a08340a264a042a05480a3604286a685a285a0836052405164a0a34065208210a685a054a05260525480815021506520
private theorem box36653_12_gram271_checked : box36653_12_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram270_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram271_run (by decide +kernel)

private def box36653_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram270_right.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520a6854085a05460524051658054806520))).map Grid.toRows)
private def box36653_12_gram272_run0 : Option (Grid 11) := box36653_12_gram272_run0Rows.map Grid.ofRows
private theorem box36653_12_gram272_run0_eq : (box36653_12_gram270_right.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520a6854085a05460524051658054806520)) = box36653_12_gram272_run0 := by decide +kernel

private def box36653_12_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram272_run0.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520))).map Grid.toRows)
private def box36653_12_gram272_run8 : Option (Grid 11) := box36653_12_gram272_run8Rows.map Grid.ofRows
private theorem box36653_12_gram272_run8_eq : (box36653_12_gram272_run0.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520)) = box36653_12_gram272_run8 := by decide +kernel

private def box36653_12_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram272_run8.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083))).map Grid.toRows)
private def box36653_12_gram272_run16 : Option (Grid 11) := box36653_12_gram272_run16Rows.map Grid.ofRows
private theorem box36653_12_gram272_run16_eq : (box36653_12_gram272_run8.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083)) = box36653_12_gram272_run16 := by decide +kernel

private def box36653_12_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram272_run16.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520))).map Grid.toRows)
private def box36653_12_gram272_run24 : Option (Grid 11) := box36653_12_gram272_run24Rows.map Grid.ofRows
private theorem box36653_12_gram272_run24_eq : (box36653_12_gram272_run16.bind (run row36653Orientation.signs 8 0xa064a654a0836453a6436543605240514380a36053606520)) = box36653_12_gram272_run24 := by decide +kernel

private def box36653_12_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram272_run24.bind (run row36653Orientation.signs 4 0xa064a654a0836453))).map Grid.toRows)
private def box36653_12_gram272_run32 : Option (Grid 11) := box36653_12_gram272_run32Rows.map Grid.ofRows
private theorem box36653_12_gram272_run32_eq : (box36653_12_gram272_run24.bind (run row36653Orientation.signs 4 0xa064a654a0836453)) = box36653_12_gram272_run32 := by decide +kernel

private theorem box36653_12_gram272_run : box36653_12_gram270_right.bind (run row36653Orientation.signs 36 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520a6854085a05460524051658054806520) = box36653_12_gram272_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520a6854085a05460524051658054806520 box36653_12_gram272_run0_eq (run_from_eq row36653Orientation.signs 8 20 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520 box36653_12_gram272_run8_eq (run_from_eq row36653Orientation.signs 8 12 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083 box36653_12_gram272_run16_eq (run_from_eq row36653Orientation.signs 8 4 0xa064a654a0836453a6436543605240514380a36053606520 box36653_12_gram272_run24_eq (box36653_12_gram272_run32_eq))))

def box36653_12_gram272 : Tree 11 := .close 36 0xa064a654a0836453a6436543605240514380a36053606520541065a853a84086a68560a4a054a083a6436052405164a054804380a3606520a6854085a05460524051658054806520
private theorem box36653_12_gram272_checked : box36653_12_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram270_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram272_run (by decide +kernel)

def box36653_12_gram270 : Tree 11 := .split 19 0x60526520a08360526520a3844380a052605240515480652065a8a28540856052405165805480 0 5 (162524551325042) box36653_12_gram271 box36653_12_gram272
private theorem box36653_12_gram270_checked : box36653_12_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram269_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram270_run box36653_12_gram270_left_eq box36653_12_gram270_right_eq box36653_12_gram271_checked box36653_12_gram272_checked

private theorem box36653_12_gram273_run : box36653_12_gram269_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram269_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram269_right

private def box36653_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram269_right 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram273_left : Option (Grid 11) := box36653_12_gram273_leftRows.map Grid.ofRows
private theorem box36653_12_gram273_left_eq : splitChild? row36653Orientation.signs box36653_12_gram269_right 0 0 0 5 (162524551325042) false = box36653_12_gram273_left := by decide +kernel

private def box36653_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram269_right 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram273_right : Option (Grid 11) := box36653_12_gram273_rightRows.map Grid.ofRows
private theorem box36653_12_gram273_right_eq : splitChild? row36653Orientation.signs box36653_12_gram269_right 0 0 0 5 (162524551325042) true = box36653_12_gram273_right := by decide +kernel

private def box36653_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram273_left.bind (run row36653Orientation.signs 6 0x612053106184318081502150))).map Grid.toRows)
private def box36653_12_gram274_run0 : Option (Grid 11) := box36653_12_gram274_run0Rows.map Grid.ofRows
private theorem box36653_12_gram274_run0_eq : (box36653_12_gram273_left.bind (run row36653Orientation.signs 6 0x612053106184318081502150)) = box36653_12_gram274_run0 := by decide +kernel

private theorem box36653_12_gram274_run : box36653_12_gram273_left.bind (run row36653Orientation.signs 6 0x612053106184318081502150) = box36653_12_gram274_run0 :=
  box36653_12_gram274_run0_eq

private def box36653_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram274_run0 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram274_left : Option (Grid 11) := box36653_12_gram274_leftRows.map Grid.ofRows
private theorem box36653_12_gram274_left_eq : splitChild? row36653Orientation.signs box36653_12_gram274_run0 0 0 0 8 (87961694398547) false = box36653_12_gram274_left := by decide +kernel

private def box36653_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram274_run0 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram274_right : Option (Grid 11) := box36653_12_gram274_rightRows.map Grid.ofRows
private theorem box36653_12_gram274_right_eq : splitChild? row36653Orientation.signs box36653_12_gram274_run0 0 0 0 8 (87961694398547) true = box36653_12_gram274_right := by decide +kernel

private def box36653_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram274_left.bind (run row36653Orientation.signs 8 0x853053a8a365a364a6856582538043808250))).map Grid.toRows)
private def box36653_12_gram275_run0 : Option (Grid 11) := box36653_12_gram275_run0Rows.map Grid.ofRows
private theorem box36653_12_gram275_run0_eq : (box36653_12_gram274_left.bind (run row36653Orientation.signs 8 0x853053a8a365a364a6856582538043808250)) = box36653_12_gram275_run0 := by decide +kernel

private def box36653_12_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram275_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_12_gram275_run8 : Option (Grid 11) := box36653_12_gram275_run8Rows.map Grid.ofRows
private theorem box36653_12_gram275_run8_eq : (box36653_12_gram275_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_12_gram275_run8 := by decide +kernel

private theorem box36653_12_gram275_run : box36653_12_gram274_left.bind (run row36653Orientation.signs 9 0x853053a8a365a364a6856582538043808250) = box36653_12_gram275_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a365a364a6856582538043808250 box36653_12_gram275_run0_eq (box36653_12_gram275_run8_eq)

def box36653_12_gram275 : Tree 11 := .close 9 0x853053a8a365a364a6856582538043808250
private theorem box36653_12_gram275_checked : box36653_12_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram274_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram275_run (by decide +kernel)

private def box36653_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram274_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543142314321548053a84286a285a38464314380318082508150))).map Grid.toRows)
private def box36653_12_gram276_run0 : Option (Grid 11) := box36653_12_gram276_run0Rows.map Grid.ofRows
private theorem box36653_12_gram276_run0_eq : (box36653_12_gram274_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543142314321548053a84286a285a38464314380318082508150)) = box36653_12_gram276_run0 := by decide +kernel

private def box36653_12_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram276_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543142314321548053a8))).map Grid.toRows)
private def box36653_12_gram276_run8 : Option (Grid 11) := box36653_12_gram276_run8Rows.map Grid.ofRows
private theorem box36653_12_gram276_run8_eq : (box36653_12_gram276_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543142314321548053a8)) = box36653_12_gram276_run8 := by decide +kernel

private def box36653_12_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram276_run8.bind (run row36653Orientation.signs 3 0x80a5a085a054))).map Grid.toRows)
private def box36653_12_gram276_run16 : Option (Grid 11) := box36653_12_gram276_run16Rows.map Grid.ofRows
private theorem box36653_12_gram276_run16_eq : (box36653_12_gram276_run8.bind (run row36653Orientation.signs 3 0x80a5a085a054)) = box36653_12_gram276_run16 := by decide +kernel

private theorem box36653_12_gram276_run : box36653_12_gram274_right.bind (run row36653Orientation.signs 19 0x80a5a085a054a083a052a342543142314321548053a84286a285a38464314380318082508150) = box36653_12_gram276_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x80a5a085a054a083a052a342543142314321548053a84286a285a38464314380318082508150 box36653_12_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80a5a085a054a083a052a342543142314321548053a8 box36653_12_gram276_run8_eq (box36653_12_gram276_run16_eq))

def box36653_12_gram276 : Tree 11 := .close 19 0x80a5a085a054a083a052a342543142314321548053a84286a285a38464314380318082508150
private theorem box36653_12_gram276_checked : box36653_12_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram274_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram276_run (by decide +kernel)

def box36653_12_gram274 : Tree 11 := .split 6 0x612053106184318081502150 0 8 (87961694398547) box36653_12_gram275 box36653_12_gram276
private theorem box36653_12_gram274_checked : box36653_12_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram273_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram274_run box36653_12_gram274_left_eq box36653_12_gram274_right_eq box36653_12_gram275_checked box36653_12_gram276_checked

private def box36653_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram273_right.bind (run row36653Orientation.signs 8 0x612061846483603240515480405154804380321040515480318081502150))).map Grid.toRows)
private def box36653_12_gram277_run0 : Option (Grid 11) := box36653_12_gram277_run0Rows.map Grid.ofRows
private theorem box36653_12_gram277_run0_eq : (box36653_12_gram273_right.bind (run row36653Orientation.signs 8 0x612061846483603240515480405154804380321040515480318081502150)) = box36653_12_gram277_run0 := by decide +kernel

private def box36653_12_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram277_run0.bind (run row36653Orientation.signs 7 0x6120618464836032405154804051))).map Grid.toRows)
private def box36653_12_gram277_run8 : Option (Grid 11) := box36653_12_gram277_run8Rows.map Grid.ofRows
private theorem box36653_12_gram277_run8_eq : (box36653_12_gram277_run0.bind (run row36653Orientation.signs 7 0x6120618464836032405154804051)) = box36653_12_gram277_run8 := by decide +kernel

private theorem box36653_12_gram277_run : box36653_12_gram273_right.bind (run row36653Orientation.signs 15 0x612061846483603240515480405154804380321040515480318081502150) = box36653_12_gram277_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x612061846483603240515480405154804380321040515480318081502150 box36653_12_gram277_run0_eq (box36653_12_gram277_run8_eq)

private def box36653_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram277_run8 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram277_left : Option (Grid 11) := box36653_12_gram277_leftRows.map Grid.ofRows
private theorem box36653_12_gram277_left_eq : splitChild? row36653Orientation.signs box36653_12_gram277_run8 0 0 0 8 (87961694398547) false = box36653_12_gram277_left := by decide +kernel

private def box36653_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram277_run8 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram277_right : Option (Grid 11) := box36653_12_gram277_rightRows.map Grid.ofRows
private theorem box36653_12_gram277_right_eq : splitChild? row36653Orientation.signs box36653_12_gram277_run8 0 0 0 8 (87961694398547) true = box36653_12_gram277_right := by decide +kernel

private def box36653_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram277_left.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321438042866184405164314231548053103210a285618464834380318082508150))).map Grid.toRows)
private def box36653_12_gram278_run0 : Option (Grid 11) := box36653_12_gram278_run0Rows.map Grid.ofRows
private theorem box36653_12_gram278_run0_eq : (box36653_12_gram277_left.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321438042866184405164314231548053103210a285618464834380318082508150)) = box36653_12_gram278_run0 := by decide +kernel

private def box36653_12_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram278_run0.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515431432182306120312053a842866184a342603232616431432143804286618440516431423154805310))).map Grid.toRows)
private def box36653_12_gram278_run8 : Option (Grid 11) := box36653_12_gram278_run8Rows.map Grid.ofRows
private theorem box36653_12_gram278_run8_eq : (box36653_12_gram278_run0.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515431432182306120312053a842866184a342603232616431432143804286618440516431423154805310)) = box36653_12_gram278_run8 := by decide +kernel

private def box36653_12_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram278_run8.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321))).map Grid.toRows)
private def box36653_12_gram278_run16 : Option (Grid 11) := box36653_12_gram278_run16Rows.map Grid.ofRows
private theorem box36653_12_gram278_run16_eq : (box36653_12_gram278_run8.bind (run row36653Orientation.signs 8 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321)) = box36653_12_gram278_run16 := by decide +kernel

private def box36653_12_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram278_run16.bind (run row36653Orientation.signs 8 0x108481624052613232614251405154314321823061203120))).map Grid.toRows)
private def box36653_12_gram278_run24 : Option (Grid 11) := box36653_12_gram278_run24Rows.map Grid.ofRows
private theorem box36653_12_gram278_run24_eq : (box36653_12_gram278_run16.bind (run row36653Orientation.signs 8 0x108481624052613232614251405154314321823061203120)) = box36653_12_gram278_run24 := by decide +kernel

private def box36653_12_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram278_run24.bind (run row36653Orientation.signs 4 0x1084816240526132))).map Grid.toRows)
private def box36653_12_gram278_run32 : Option (Grid 11) := box36653_12_gram278_run32Rows.map Grid.ofRows
private theorem box36653_12_gram278_run32_eq : (box36653_12_gram278_run24.bind (run row36653Orientation.signs 4 0x1084816240526132)) = box36653_12_gram278_run32 := by decide +kernel

private theorem box36653_12_gram278_run : box36653_12_gram277_left.bind (run row36653Orientation.signs 36 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321438042866184405164314231548053103210a285618464834380318082508150) = box36653_12_gram278_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321438042866184405164314231548053103210a285618464834380318082508150 box36653_12_gram278_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x10848162405261323261425140515431432182306120312053a842866184a342603232616431432143804286618440516431423154805310 box36653_12_gram278_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321 box36653_12_gram278_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x108481624052613232614251405154314321823061203120 box36653_12_gram278_run24_eq (box36653_12_gram278_run32_eq))))

def box36653_12_gram278 : Tree 11 := .close 36 0x10848162405261323261425140515431432182306120312053a842866184a3426032326164314321438042866184405164314231548053103210a285618464834380318082508150
private theorem box36653_12_gram278_checked : box36653_12_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram277_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram278_run (by decide +kernel)

private def box36653_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram277_right.bind (run row36653Orientation.signs 8 0x504154204210428640864063605240526531643143216520532061204286618460524051643142316580548053804380318082508150))).map Grid.toRows)
private def box36653_12_gram279_run0 : Option (Grid 11) := box36653_12_gram279_run0Rows.map Grid.ofRows
private theorem box36653_12_gram279_run0_eq : (box36653_12_gram277_right.bind (run row36653Orientation.signs 8 0x504154204210428640864063605240526531643143216520532061204286618460524051643142316580548053804380318082508150)) = box36653_12_gram279_run0 := by decide +kernel

private def box36653_12_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram279_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408640636052405265316431432165205320612042866184605240516431))).map Grid.toRows)
private def box36653_12_gram279_run8 : Option (Grid 11) := box36653_12_gram279_run8Rows.map Grid.ofRows
private theorem box36653_12_gram279_run8_eq : (box36653_12_gram279_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408640636052405265316431432165205320612042866184605240516431)) = box36653_12_gram279_run8 := by decide +kernel

private def box36653_12_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram279_run8.bind (run row36653Orientation.signs 8 0x50415420421042864086406360524052653164314321))).map Grid.toRows)
private def box36653_12_gram279_run16 : Option (Grid 11) := box36653_12_gram279_run16Rows.map Grid.ofRows
private theorem box36653_12_gram279_run16_eq : (box36653_12_gram279_run8.bind (run row36653Orientation.signs 8 0x50415420421042864086406360524052653164314321)) = box36653_12_gram279_run16 := by decide +kernel

private def box36653_12_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram279_run16.bind (run row36653Orientation.signs 3 0x504154204210))).map Grid.toRows)
private def box36653_12_gram279_run24 : Option (Grid 11) := box36653_12_gram279_run24Rows.map Grid.ofRows
private theorem box36653_12_gram279_run24_eq : (box36653_12_gram279_run16.bind (run row36653Orientation.signs 3 0x504154204210)) = box36653_12_gram279_run24 := by decide +kernel

private theorem box36653_12_gram279_run : box36653_12_gram277_right.bind (run row36653Orientation.signs 27 0x504154204210428640864063605240526531643143216520532061204286618460524051643142316580548053804380318082508150) = box36653_12_gram279_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x504154204210428640864063605240526531643143216520532061204286618460524051643142316580548053804380318082508150 box36653_12_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5041542042104286408640636052405265316431432165205320612042866184605240516431 box36653_12_gram279_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x50415420421042864086406360524052653164314321 box36653_12_gram279_run16_eq (box36653_12_gram279_run24_eq)))

def box36653_12_gram279 : Tree 11 := .close 27 0x504154204210428640864063605240526531643143216520532061204286618460524051643142316580548053804380318082508150
private theorem box36653_12_gram279_checked : box36653_12_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram277_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram279_run (by decide +kernel)

def box36653_12_gram277 : Tree 11 := .split 15 0x612061846483603240515480405154804380321040515480318081502150 0 8 (87961694398547) box36653_12_gram278 box36653_12_gram279
private theorem box36653_12_gram277_checked : box36653_12_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram273_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram277_run box36653_12_gram277_left_eq box36653_12_gram277_right_eq box36653_12_gram278_checked box36653_12_gram279_checked

def box36653_12_gram273 : Tree 11 := .split 0 0x0 0 5 (162524551325042) box36653_12_gram274 box36653_12_gram277
private theorem box36653_12_gram273_checked : box36653_12_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram269_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram273_run box36653_12_gram273_left_eq box36653_12_gram273_right_eq box36653_12_gram274_checked box36653_12_gram277_checked

def box36653_12_gram269 : Tree 11 := .split 0 0x0 5 8 (-125243122861796) box36653_12_gram270 box36653_12_gram273
private theorem box36653_12_gram269_checked : box36653_12_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram255_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram269_run box36653_12_gram269_left_eq box36653_12_gram269_right_eq box36653_12_gram270_checked box36653_12_gram273_checked

def box36653_12_gram255 : Tree 11 := .split 2 0x42512150 0 8 (75534551577465) box36653_12_gram256 box36653_12_gram269
theorem box36653_12_gram255_checked : box36653_12_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram254_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram255_run box36653_12_gram255_left_eq box36653_12_gram255_right_eq box36653_12_gram256_checked box36653_12_gram269_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
