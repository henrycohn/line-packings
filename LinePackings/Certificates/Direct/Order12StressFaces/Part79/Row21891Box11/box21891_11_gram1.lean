module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11.Bounds

/-! # Gram checks for row 21891 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram0_left.bind (run row21891Orientation.signs 26 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a04221303210))).map Grid.toRows)
private def box21891_11_gram1_run0 : Option (Grid 12) := box21891_11_gram1_run0Rows.map Grid.ofRows
private theorem box21891_11_gram1_run0_eq : (box21891_11_gram0_left.bind (run row21891Orientation.signs 26 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a04221303210)) = box21891_11_gram1_run0 := by decide +kernel

private theorem box21891_11_gram1_run : box21891_11_gram0_left.bind (run row21891Orientation.signs 26 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a04221303210) = box21891_11_gram1_run0 :=
  box21891_11_gram1_run0_eq

private def box21891_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram1_run0 0 0 1 2 (85260356554444) false).map Grid.toRows)
private def box21891_11_gram1_left : Option (Grid 12) := box21891_11_gram1_leftRows.map Grid.ofRows
private theorem box21891_11_gram1_left_eq : splitChild? row21891Orientation.signs box21891_11_gram1_run0 0 0 1 2 (85260356554444) false = box21891_11_gram1_left := by decide +kernel

private def box21891_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram1_run0 0 0 1 2 (85260356554444) true).map Grid.toRows)
private def box21891_11_gram1_right : Option (Grid 12) := box21891_11_gram1_rightRows.map Grid.ofRows
private theorem box21891_11_gram1_right_eq : splitChild? row21891Orientation.signs box21891_11_gram1_run0 0 0 1 2 (85260356554444) true = box21891_11_gram1_right := by decide +kernel

private def box21891_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram1_left.bind (run row21891Orientation.signs 2 0xa0515021))).map Grid.toRows)
private def box21891_11_gram2_run0 : Option (Grid 12) := box21891_11_gram2_run0Rows.map Grid.ofRows
private theorem box21891_11_gram2_run0_eq : (box21891_11_gram1_left.bind (run row21891Orientation.signs 2 0xa0515021)) = box21891_11_gram2_run0 := by decide +kernel

private theorem box21891_11_gram2_run : box21891_11_gram1_left.bind (run row21891Orientation.signs 2 0xa0515021) = box21891_11_gram2_run0 :=
  box21891_11_gram2_run0_eq

private def box21891_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram2_run0 0 0 2 4 (-131807077352544) false).map Grid.toRows)
private def box21891_11_gram2_left : Option (Grid 12) := box21891_11_gram2_leftRows.map Grid.ofRows
private theorem box21891_11_gram2_left_eq : splitChild? row21891Orientation.signs box21891_11_gram2_run0 0 0 2 4 (-131807077352544) false = box21891_11_gram2_left := by decide +kernel

private def box21891_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram2_run0 0 0 2 4 (-131807077352544) true).map Grid.toRows)
private def box21891_11_gram2_right : Option (Grid 12) := box21891_11_gram2_rightRows.map Grid.ofRows
private theorem box21891_11_gram2_right_eq : splitChild? row21891Orientation.signs box21891_11_gram2_run0 0 0 2 4 (-131807077352544) true = box21891_11_gram2_right := by decide +kernel

private def box21891_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram2_left.bind (run row21891Orientation.signs 3 0x51a0a142a042))).map Grid.toRows)
private def box21891_11_gram3_run0 : Option (Grid 12) := box21891_11_gram3_run0Rows.map Grid.ofRows
private theorem box21891_11_gram3_run0_eq : (box21891_11_gram2_left.bind (run row21891Orientation.signs 3 0x51a0a142a042)) = box21891_11_gram3_run0 := by decide +kernel

private theorem box21891_11_gram3_run : box21891_11_gram2_left.bind (run row21891Orientation.signs 3 0x51a0a142a042) = box21891_11_gram3_run0 :=
  box21891_11_gram3_run0_eq

def box21891_11_gram3 : Tree 12 := .close 3 0x51a0a142a042
private theorem box21891_11_gram3_checked : box21891_11_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram3_run (by decide +kernel)

private def box21891_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_11_gram4_run0 : Option (Grid 12) := box21891_11_gram4_run0Rows.map Grid.ofRows
private theorem box21891_11_gram4_run0_eq : (box21891_11_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_11_gram4_run0 := by decide +kernel

private theorem box21891_11_gram4_run : box21891_11_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_11_gram4_run0 :=
  box21891_11_gram4_run0_eq

private def box21891_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram4_run0 0 0 1 2 (69992577481521) false).map Grid.toRows)
private def box21891_11_gram4_left : Option (Grid 12) := box21891_11_gram4_leftRows.map Grid.ofRows
private theorem box21891_11_gram4_left_eq : splitChild? row21891Orientation.signs box21891_11_gram4_run0 0 0 1 2 (69992577481521) false = box21891_11_gram4_left := by decide +kernel

private def box21891_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram4_run0 0 0 1 2 (69992577481521) true).map Grid.toRows)
private def box21891_11_gram4_right : Option (Grid 12) := box21891_11_gram4_rightRows.map Grid.ofRows
private theorem box21891_11_gram4_right_eq : splitChild? row21891Orientation.signs box21891_11_gram4_run0 0 0 1 2 (69992577481521) true = box21891_11_gram4_right := by decide +kernel

private def box21891_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram4_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_11_gram5_run0 : Option (Grid 12) := box21891_11_gram5_run0Rows.map Grid.ofRows
private theorem box21891_11_gram5_run0_eq : (box21891_11_gram4_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_11_gram5_run0 := by decide +kernel

private theorem box21891_11_gram5_run : box21891_11_gram4_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_11_gram5_run0 :=
  box21891_11_gram5_run0_eq

def box21891_11_gram5 : Tree 12 := .close 2 0x31203251
private theorem box21891_11_gram5_checked : box21891_11_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram5_run (by decide +kernel)

private def box21891_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram4_right.bind (run row21891Orientation.signs 28 0xb083b3a2b2a6b6a9a821a9606072a73280328271702171a4a674a253a732a321a253a051a321a253a342a1427032a3217321532143213210))).map Grid.toRows)
private def box21891_11_gram6_run0 : Option (Grid 12) := box21891_11_gram6_run0Rows.map Grid.ofRows
private theorem box21891_11_gram6_run0_eq : (box21891_11_gram4_right.bind (run row21891Orientation.signs 28 0xb083b3a2b2a6b6a9a821a9606072a73280328271702171a4a674a253a732a321a253a051a321a253a342a1427032a3217321532143213210)) = box21891_11_gram6_run0 := by decide +kernel

private theorem box21891_11_gram6_run : box21891_11_gram4_right.bind (run row21891Orientation.signs 28 0xb083b3a2b2a6b6a9a821a9606072a73280328271702171a4a674a253a732a321a253a051a321a253a342a1427032a3217321532143213210) = box21891_11_gram6_run0 :=
  box21891_11_gram6_run0_eq

private def box21891_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram6_run0 0 0 2 4 (-119199955808844) false).map Grid.toRows)
private def box21891_11_gram6_left : Option (Grid 12) := box21891_11_gram6_leftRows.map Grid.ofRows
private theorem box21891_11_gram6_left_eq : splitChild? row21891Orientation.signs box21891_11_gram6_run0 0 0 2 4 (-119199955808844) false = box21891_11_gram6_left := by decide +kernel

private def box21891_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram6_run0 0 0 2 4 (-119199955808844) true).map Grid.toRows)
private def box21891_11_gram6_right : Option (Grid 12) := box21891_11_gram6_rightRows.map Grid.ofRows
private theorem box21891_11_gram6_right_eq : splitChild? row21891Orientation.signs box21891_11_gram6_run0 0 0 2 4 (-119199955808844) true = box21891_11_gram6_right := by decide +kernel

private def box21891_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram6_left.bind (run row21891Orientation.signs 26 0xa8b6a6748693a832a732867182719861b690b0a671a4a674b0839163a253b3a28672637261726072a7627642a342a732a2414321))).map Grid.toRows)
private def box21891_11_gram7_run0 : Option (Grid 12) := box21891_11_gram7_run0Rows.map Grid.ofRows
private theorem box21891_11_gram7_run0_eq : (box21891_11_gram6_left.bind (run row21891Orientation.signs 26 0xa8b6a6748693a832a732867182719861b690b0a671a4a674b0839163a253b3a28672637261726072a7627642a342a732a2414321)) = box21891_11_gram7_run0 := by decide +kernel

private theorem box21891_11_gram7_run : box21891_11_gram6_left.bind (run row21891Orientation.signs 26 0xa8b6a6748693a832a732867182719861b690b0a671a4a674b0839163a253b3a28672637261726072a7627642a342a732a2414321) = box21891_11_gram7_run0 :=
  box21891_11_gram7_run0_eq

def box21891_11_gram7 : Tree 12 := .close 26 0xa8b6a6748693a832a732867182719861b690b0a671a4a674b0839163a253b3a28672637261726072a7627642a342a732a2414321
private theorem box21891_11_gram7_checked : box21891_11_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram7_run (by decide +kernel)

private def box21891_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram6_right.bind (run row21891Orientation.signs 24 0xb0a6b086b69086bab0a6b0868693b083b3a286719861b690b2a6b0a671a4a67491638672637261726072a76276427042))).map Grid.toRows)
private def box21891_11_gram8_run0 : Option (Grid 12) := box21891_11_gram8_run0Rows.map Grid.ofRows
private theorem box21891_11_gram8_run0_eq : (box21891_11_gram6_right.bind (run row21891Orientation.signs 24 0xb0a6b086b69086bab0a6b0868693b083b3a286719861b690b2a6b0a671a4a67491638672637261726072a76276427042)) = box21891_11_gram8_run0 := by decide +kernel

private theorem box21891_11_gram8_run : box21891_11_gram6_right.bind (run row21891Orientation.signs 24 0xb0a6b086b69086bab0a6b0868693b083b3a286719861b690b2a6b0a671a4a67491638672637261726072a76276427042) = box21891_11_gram8_run0 :=
  box21891_11_gram8_run0_eq

def box21891_11_gram8 : Tree 12 := .close 24 0xb0a6b086b69086bab0a6b0868693b083b3a286719861b690b2a6b0a671a4a67491638672637261726072a76276427042
private theorem box21891_11_gram8_checked : box21891_11_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram8_run (by decide +kernel)

def box21891_11_gram6 : Tree 12 := .split 28 0xb083b3a2b2a6b6a9a821a9606072a73280328271702171a4a674a253a732a321a253a051a321a253a342a1427032a3217321532143213210 2 4 (-119199955808844) box21891_11_gram7 box21891_11_gram8
private theorem box21891_11_gram6_checked : box21891_11_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram6_run box21891_11_gram6_left_eq box21891_11_gram6_right_eq box21891_11_gram7_checked box21891_11_gram8_checked

def box21891_11_gram4 : Tree 12 := .split 1 0x7642 1 2 (69992577481521) box21891_11_gram5 box21891_11_gram6
private theorem box21891_11_gram4_checked : box21891_11_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram4_run box21891_11_gram4_left_eq box21891_11_gram4_right_eq box21891_11_gram5_checked box21891_11_gram6_checked

def box21891_11_gram2 : Tree 12 := .split 2 0xa0515021 2 4 (-131807077352544) box21891_11_gram3 box21891_11_gram4
private theorem box21891_11_gram2_checked : box21891_11_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram2_run box21891_11_gram2_left_eq box21891_11_gram2_right_eq box21891_11_gram3_checked box21891_11_gram4_checked

private def box21891_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031a321732143215021a9602130321071a4a674a753a253437260727642a342a142a7327532813270328271a051a341a24182314231a32173214321502121303210))).map Grid.toRows)
private def box21891_11_gram9_run0 : Option (Grid 12) := box21891_11_gram9_run0Rows.map Grid.ofRows
private theorem box21891_11_gram9_run0_eq : (box21891_11_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031a321732143215021a9602130321071a4a674a753a253437260727642a342a142a7327532813270328271a051a341a24182314231a32173214321502121303210)) = box21891_11_gram9_run0 := by decide +kernel

private def box21891_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram9_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031))).map Grid.toRows)
private def box21891_11_gram9_run32 : Option (Grid 12) := box21891_11_gram9_run32Rows.map Grid.ofRows
private theorem box21891_11_gram9_run32_eq : (box21891_11_gram9_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031)) = box21891_11_gram9_run32 := by decide +kernel

private def box21891_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram9_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051))).map Grid.toRows)
private def box21891_11_gram9_run64 : Option (Grid 12) := box21891_11_gram9_run64Rows.map Grid.ofRows
private theorem box21891_11_gram9_run64_eq : (box21891_11_gram9_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051)) = box21891_11_gram9_run64 := by decide +kernel

private def box21891_11_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram9_run64.bind (run row21891Orientation.signs 16 0xb0a6b086a6748693637260727642a732987186719761a05142319721a3217321))).map Grid.toRows)
private def box21891_11_gram9_run96 : Option (Grid 12) := box21891_11_gram9_run96Rows.map Grid.ofRows
private theorem box21891_11_gram9_run96_eq : (box21891_11_gram9_run64.bind (run row21891Orientation.signs 16 0xb0a6b086a6748693637260727642a732987186719761a05142319721a3217321)) = box21891_11_gram9_run96 := by decide +kernel

private theorem box21891_11_gram9_run : box21891_11_gram1_right.bind (run row21891Orientation.signs 112 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031a321732143215021a9602130321071a4a674a753a253437260727642a342a142a7327532813270328271a051a341a24182314231a32173214321502121303210) = box21891_11_gram9_run96 :=
  run_from_eq row21891Orientation.signs 32 80 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031a321732143215021a9602130321071a4a674a753a253437260727642a342a142a7327532813270328271a051a341a24182314231a32173214321502121303210 box21891_11_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 48 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031 box21891_11_gram9_run32_eq (run_from_eq row21891Orientation.signs 32 16 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051 box21891_11_gram9_run64_eq (box21891_11_gram9_run96_eq)))

def box21891_11_gram9 : Tree 12 := .close 112 0xb0a6b086a6748693637260727642a732987186719761a05142319721a32173215021b690916021309210321098bab0a671a470a4a6746174976470648693b0839163a253b3a261a263724372617260727642a832a7328132803253718271a051a341823142314031a821a321732143215021a960946021303210b6a9b2a671a470a4a674a253437260727642a7328132703253718271a051a341823142314031a321732143215021a9602130321071a4a674a753a253437260727642a342a142a7327532813270328271a051a341a24182314231a32173214321502121303210
private theorem box21891_11_gram9_checked : box21891_11_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram9_run (by decide +kernel)

def box21891_11_gram1 : Tree 12 := .split 26 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a04221303210 1 2 (85260356554444) box21891_11_gram2 box21891_11_gram9
theorem box21891_11_gram1_checked : box21891_11_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram1_run box21891_11_gram1_left_eq box21891_11_gram1_right_eq box21891_11_gram2_checked box21891_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
