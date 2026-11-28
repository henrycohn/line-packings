module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram7_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_13_gram17_run0 : Option (Grid 12) := box23830_13_gram17_run0Rows.map Grid.ofRows
private theorem box23830_13_gram17_run0_eq : (box23830_13_gram7_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_13_gram17_run0 := by decide +kernel

private theorem box23830_13_gram17_run : box23830_13_gram7_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_13_gram17_run0 :=
  box23830_13_gram17_run0_eq

private def box23830_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram17_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23830_13_gram17_left : Option (Grid 12) := box23830_13_gram17_leftRows.map Grid.ofRows
private theorem box23830_13_gram17_left_eq : splitChild? row23830Orientation.signs box23830_13_gram17_run0 0 0 0 5 (176737634209115) false = box23830_13_gram17_left := by decide +kernel

private def box23830_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram17_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23830_13_gram17_right : Option (Grid 12) := box23830_13_gram17_rightRows.map Grid.ofRows
private theorem box23830_13_gram17_right_eq : splitChild? row23830Orientation.signs box23830_13_gram17_run0 0 0 0 5 (176737634209115) true = box23830_13_gram17_right := by decide +kernel

private def box23830_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram17_left.bind (run row23830Orientation.signs 26 0x753271327321432121307120321073857532703221303210425321303210213032102130b720321073854351b051405121505310))).map Grid.toRows)
private def box23830_13_gram18_run0 : Option (Grid 12) := box23830_13_gram18_run0Rows.map Grid.ofRows
private theorem box23830_13_gram18_run0_eq : (box23830_13_gram17_left.bind (run row23830Orientation.signs 26 0x753271327321432121307120321073857532703221303210425321303210213032102130b720321073854351b051405121505310)) = box23830_13_gram18_run0 := by decide +kernel

private theorem box23830_13_gram18_run : box23830_13_gram17_left.bind (run row23830Orientation.signs 26 0x753271327321432121307120321073857532703221303210425321303210213032102130b720321073854351b051405121505310) = box23830_13_gram18_run0 :=
  box23830_13_gram18_run0_eq

private def box23830_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram18_run0 0 0 1 11 (86893680194448) false).map Grid.toRows)
private def box23830_13_gram18_left : Option (Grid 12) := box23830_13_gram18_leftRows.map Grid.ofRows
private theorem box23830_13_gram18_left_eq : splitChild? row23830Orientation.signs box23830_13_gram18_run0 0 0 1 11 (86893680194448) false = box23830_13_gram18_left := by decide +kernel

private def box23830_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram18_run0 0 0 1 11 (86893680194448) true).map Grid.toRows)
private def box23830_13_gram18_right : Option (Grid 12) := box23830_13_gram18_rightRows.map Grid.ofRows
private theorem box23830_13_gram18_right_eq : splitChild? row23830Orientation.signs box23830_13_gram18_run0 0 0 1 11 (86893680194448) true = box23830_13_gram18_right := by decide +kernel

private def box23830_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram18_left.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a442537053904375327432432194b064b0b6907420431073854253904386427532843243514051432194b064b0b690b21073858253425385b154b1b781b251b051))).map Grid.toRows)
private def box23830_13_gram19_run0 : Option (Grid 12) := box23830_13_gram19_run0Rows.map Grid.ofRows
private theorem box23830_13_gram19_run0_eq : (box23830_13_gram18_left.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a442537053904375327432432194b064b0b6907420431073854253904386427532843243514051432194b064b0b690b21073858253425385b154b1b781b251b051)) = box23830_13_gram19_run0 := by decide +kernel

private def box23830_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram19_run0.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a4))).map Grid.toRows)
private def box23830_13_gram19_run32 : Option (Grid 12) := box23830_13_gram19_run32Rows.map Grid.ofRows
private theorem box23830_13_gram19_run32_eq : (box23830_13_gram19_run0.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a4)) = box23830_13_gram19_run32 := by decide +kernel

private def box23830_13_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram19_run32.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a67385))).map Grid.toRows)
private def box23830_13_gram19_run64 : Option (Grid 12) := box23830_13_gram19_run64Rows.map Grid.ofRows
private theorem box23830_13_gram19_run64_eq : (box23830_13_gram19_run32.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a67385)) = box23830_13_gram19_run64 := by decide +kernel

private def box23830_13_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram19_run64.bind (run row23830Orientation.signs 1 0x9460))).map Grid.toRows)
private def box23830_13_gram19_run96 : Option (Grid 12) := box23830_13_gram19_run96Rows.map Grid.ofRows
private theorem box23830_13_gram19_run96_eq : (box23830_13_gram19_run64.bind (run row23830Orientation.signs 1 0x9460)) = box23830_13_gram19_run96 := by decide +kernel

private theorem box23830_13_gram19_run : box23830_13_gram18_left.bind (run row23830Orientation.signs 97 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a442537053904375327432432194b064b0b6907420431073854253904386427532843243514051432194b064b0b690b21073858253425385b154b1b781b251b051) = box23830_13_gram19_run96 :=
  run_from_eq row23830Orientation.signs 32 65 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a442537053904375327432432194b064b0b6907420431073854253904386427532843243514051432194b064b0b690b21073858253425385b154b1b781b251b051 box23830_13_gram19_run0_eq (run_from_eq row23830Orientation.signs 32 33 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a4 box23830_13_gram19_run32_eq (run_from_eq row23830Orientation.signs 32 1 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a67385 box23830_13_gram19_run64_eq (box23830_13_gram19_run96_eq)))

def box23830_13_gram19 : Tree 12 := .close 97 0x946060b764a774a6b7867685867576a465b265727562753286b164b0b690b76064a774a6738576a4904365b261726072753276b094b064b0b690742064a774a6738576a4425370539043607275327432432176b094b064b0b690742064a7738576a442537053904361b28672607275327432432176b094b064b0b6907420738576a442537053904375327432432194b064b0b6907420431073854253904386427532843243514051432194b064b0b690b21073858253425385b154b1b781b251b051
private theorem box23830_13_gram19_checked : box23830_13_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram19_run (by decide +kernel)

private def box23830_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram18_right.bind (run row23830Orientation.signs 25 0x64b0b690904394b09043432194b0742042539043432194b042539043432194b0431042534351425140514321425354b1b051))).map Grid.toRows)
private def box23830_13_gram20_run0 : Option (Grid 12) := box23830_13_gram20_run0Rows.map Grid.ofRows
private theorem box23830_13_gram20_run0_eq : (box23830_13_gram18_right.bind (run row23830Orientation.signs 25 0x64b0b690904394b09043432194b0742042539043432194b042539043432194b0431042534351425140514321425354b1b051)) = box23830_13_gram20_run0 := by decide +kernel

private theorem box23830_13_gram20_run : box23830_13_gram18_right.bind (run row23830Orientation.signs 25 0x64b0b690904394b09043432194b0742042539043432194b042539043432194b0431042534351425140514321425354b1b051) = box23830_13_gram20_run0 :=
  box23830_13_gram20_run0_eq

private def box23830_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram20_run0 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box23830_13_gram20_left : Option (Grid 12) := box23830_13_gram20_leftRows.map Grid.ofRows
private theorem box23830_13_gram20_left_eq : splitChild? row23830Orientation.signs box23830_13_gram20_run0 0 0 0 5 (171367242271372) false = box23830_13_gram20_left := by decide +kernel

private def box23830_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram20_run0 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box23830_13_gram20_right : Option (Grid 12) := box23830_13_gram20_rightRows.map Grid.ofRows
private theorem box23830_13_gram20_right_eq : splitChild? row23830Orientation.signs box23830_13_gram20_run0 0 0 0 5 (171367242271372) true = box23830_13_gram20_right := by decide +kernel

private def box23830_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram20_left.bind (run row23830Orientation.signs 32 0x946064a774a676a490436072765270527532743243514251405173214321502194b064b0b6902130742053207120321064a7738576a4904365b27642753274324351b2514251b0514051432121505310))).map Grid.toRows)
private def box23830_13_gram21_run0 : Option (Grid 12) := box23830_13_gram21_run0Rows.map Grid.ofRows
private theorem box23830_13_gram21_run0_eq : (box23830_13_gram20_left.bind (run row23830Orientation.signs 32 0x946064a774a676a490436072765270527532743243514251405173214321502194b064b0b6902130742053207120321064a7738576a4904365b27642753274324351b2514251b0514051432121505310)) = box23830_13_gram21_run0 := by decide +kernel

private def box23830_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram21_run0.bind (run row23830Orientation.signs 8 0x946064a774a676a49043607276527052))).map Grid.toRows)
private def box23830_13_gram21_run32 : Option (Grid 12) := box23830_13_gram21_run32Rows.map Grid.ofRows
private theorem box23830_13_gram21_run32_eq : (box23830_13_gram21_run0.bind (run row23830Orientation.signs 8 0x946064a774a676a49043607276527052)) = box23830_13_gram21_run32 := by decide +kernel

private theorem box23830_13_gram21_run : box23830_13_gram20_left.bind (run row23830Orientation.signs 40 0x946064a774a676a490436072765270527532743243514251405173214321502194b064b0b6902130742053207120321064a7738576a4904365b27642753274324351b2514251b0514051432121505310) = box23830_13_gram21_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x946064a774a676a490436072765270527532743243514251405173214321502194b064b0b6902130742053207120321064a7738576a4904365b27642753274324351b2514251b0514051432121505310 box23830_13_gram21_run0_eq (box23830_13_gram21_run32_eq)

def box23830_13_gram21 : Tree 12 := .close 40 0x946064a774a676a490436072765270527532743243514251405173214321502194b064b0b6902130742053207120321064a7738576a4904365b27642753274324351b2514251b0514051432121505310
private theorem box23830_13_gram21_checked : box23830_13_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram21_run (by decide +kernel)

private def box23830_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram20_right.bind (run row23830Orientation.signs 32 0x97a4a96497b094b064b0b69064a774a676a490436072976270527642b73275327432b781b25194b064b0b690924074203210738576a44253904374327132b35143514251b051405121505310))).map Grid.toRows)
private def box23830_13_gram22_run0 : Option (Grid 12) := box23830_13_gram22_run0Rows.map Grid.ofRows
private theorem box23830_13_gram22_run0_eq : (box23830_13_gram20_right.bind (run row23830Orientation.signs 32 0x97a4a96497b094b064b0b69064a774a676a490436072976270527642b73275327432b781b25194b064b0b690924074203210738576a44253904374327132b35143514251b051405121505310)) = box23830_13_gram22_run0 := by decide +kernel

private def box23830_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram22_run0.bind (run row23830Orientation.signs 6 0x97a4a96497b094b064b0b690))).map Grid.toRows)
private def box23830_13_gram22_run32 : Option (Grid 12) := box23830_13_gram22_run32Rows.map Grid.ofRows
private theorem box23830_13_gram22_run32_eq : (box23830_13_gram22_run0.bind (run row23830Orientation.signs 6 0x97a4a96497b094b064b0b690)) = box23830_13_gram22_run32 := by decide +kernel

private theorem box23830_13_gram22_run : box23830_13_gram20_right.bind (run row23830Orientation.signs 38 0x97a4a96497b094b064b0b69064a774a676a490436072976270527642b73275327432b781b25194b064b0b690924074203210738576a44253904374327132b35143514251b051405121505310) = box23830_13_gram22_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x97a4a96497b094b064b0b69064a774a676a490436072976270527642b73275327432b781b25194b064b0b690924074203210738576a44253904374327132b35143514251b051405121505310 box23830_13_gram22_run0_eq (box23830_13_gram22_run32_eq)

def box23830_13_gram22 : Tree 12 := .close 38 0x97a4a96497b094b064b0b69064a774a676a490436072976270527642b73275327432b781b25194b064b0b690924074203210738576a44253904374327132b35143514251b051405121505310
private theorem box23830_13_gram22_checked : box23830_13_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram22_run (by decide +kernel)

def box23830_13_gram20 : Tree 12 := .split 25 0x64b0b690904394b09043432194b0742042539043432194b042539043432194b0431042534351425140514321425354b1b051 0 5 (171367242271372) box23830_13_gram21 box23830_13_gram22
private theorem box23830_13_gram20_checked : box23830_13_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram20_run box23830_13_gram20_left_eq box23830_13_gram20_right_eq box23830_13_gram21_checked box23830_13_gram22_checked

def box23830_13_gram18 : Tree 12 := .split 26 0x753271327321432121307120321073857532703221303210425321303210213032102130b720321073854351b051405121505310 1 11 (86893680194448) box23830_13_gram19 box23830_13_gram20
private theorem box23830_13_gram18_checked : box23830_13_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram18_run box23830_13_gram18_left_eq box23830_13_gram18_right_eq box23830_13_gram19_checked box23830_13_gram20_checked

private def box23830_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram17_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_13_gram23_run0 : Option (Grid 12) := box23830_13_gram23_run0Rows.map Grid.ofRows
private theorem box23830_13_gram23_run0_eq : (box23830_13_gram17_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_13_gram23_run0 := by decide +kernel

private theorem box23830_13_gram23_run : box23830_13_gram17_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_13_gram23_run0 :=
  box23830_13_gram23_run0_eq

private def box23830_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram23_run0 0 0 1 11 (86893680194448) false).map Grid.toRows)
private def box23830_13_gram23_left : Option (Grid 12) := box23830_13_gram23_leftRows.map Grid.ofRows
private theorem box23830_13_gram23_left_eq : splitChild? row23830Orientation.signs box23830_13_gram23_run0 0 0 1 11 (86893680194448) false = box23830_13_gram23_left := by decide +kernel

private def box23830_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram23_run0 0 0 1 11 (86893680194448) true).map Grid.toRows)
private def box23830_13_gram23_right : Option (Grid 12) := box23830_13_gram23_rightRows.map Grid.ofRows
private theorem box23830_13_gram23_right_eq : splitChild? row23830Orientation.signs box23830_13_gram23_run0 0 0 1 11 (86893680194448) true = box23830_13_gram23_right := by decide +kernel

private def box23830_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram23_left.bind (run row23830Orientation.signs 19 0x94b064b0b69064903240742042539043703294b032407385425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_13_gram24_run0 : Option (Grid 12) := box23830_13_gram24_run0Rows.map Grid.ofRows
private theorem box23830_13_gram24_run0_eq : (box23830_13_gram23_left.bind (run row23830Orientation.signs 19 0x94b064b0b69064903240742042539043703294b032407385425390434351405194b054b1b051)) = box23830_13_gram24_run0 := by decide +kernel

private theorem box23830_13_gram24_run : box23830_13_gram23_left.bind (run row23830Orientation.signs 19 0x94b064b0b69064903240742042539043703294b032407385425390434351405194b054b1b051) = box23830_13_gram24_run0 :=
  box23830_13_gram24_run0_eq

private def box23830_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram24_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box23830_13_gram24_left : Option (Grid 12) := box23830_13_gram24_leftRows.map Grid.ofRows
private theorem box23830_13_gram24_left_eq : splitChild? row23830Orientation.signs box23830_13_gram24_run0 0 0 0 5 (182108026146858) false = box23830_13_gram24_left := by decide +kernel

private def box23830_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram24_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box23830_13_gram24_right : Option (Grid 12) := box23830_13_gram24_rightRows.map Grid.ofRows
private theorem box23830_13_gram24_right_eq : splitChild? row23830Orientation.signs box23830_13_gram24_run0 0 0 0 5 (182108026146858) true = box23830_13_gram24_right := by decide +kernel

private def box23830_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram24_left.bind (run row23830Orientation.signs 26 0x906490436072704294b064b0b69064a774a676a460727642743264b0b69064903240742076a44253705390434351b05140515310))).map Grid.toRows)
private def box23830_13_gram25_run0 : Option (Grid 12) := box23830_13_gram25_run0Rows.map Grid.ofRows
private theorem box23830_13_gram25_run0_eq : (box23830_13_gram24_left.bind (run row23830Orientation.signs 26 0x906490436072704294b064b0b69064a774a676a460727642743264b0b69064903240742076a44253705390434351b05140515310)) = box23830_13_gram25_run0 := by decide +kernel

private theorem box23830_13_gram25_run : box23830_13_gram24_left.bind (run row23830Orientation.signs 26 0x906490436072704294b064b0b69064a774a676a460727642743264b0b69064903240742076a44253705390434351b05140515310) = box23830_13_gram25_run0 :=
  box23830_13_gram25_run0_eq

def box23830_13_gram25 : Tree 12 := .close 26 0x906490436072704294b064b0b69064a774a676a460727642743264b0b69064903240742076a44253705390434351b05140515310
private theorem box23830_13_gram25_checked : box23830_13_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram25_run (by decide +kernel)

private def box23830_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram24_right.bind (run row23830Orientation.signs 27 0x64b0b69064a774a676a490436072705276427532743294b064b0b690649032407420738576a442539043753274324351b05140515310))).map Grid.toRows)
private def box23830_13_gram26_run0 : Option (Grid 12) := box23830_13_gram26_run0Rows.map Grid.ofRows
private theorem box23830_13_gram26_run0_eq : (box23830_13_gram24_right.bind (run row23830Orientation.signs 27 0x64b0b69064a774a676a490436072705276427532743294b064b0b690649032407420738576a442539043753274324351b05140515310)) = box23830_13_gram26_run0 := by decide +kernel

private theorem box23830_13_gram26_run : box23830_13_gram24_right.bind (run row23830Orientation.signs 27 0x64b0b69064a774a676a490436072705276427532743294b064b0b690649032407420738576a442539043753274324351b05140515310) = box23830_13_gram26_run0 :=
  box23830_13_gram26_run0_eq

def box23830_13_gram26 : Tree 12 := .close 27 0x64b0b69064a774a676a490436072705276427532743294b064b0b690649032407420738576a442539043753274324351b05140515310
private theorem box23830_13_gram26_checked : box23830_13_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram26_run (by decide +kernel)

def box23830_13_gram24 : Tree 12 := .split 19 0x94b064b0b69064903240742042539043703294b032407385425390434351405194b054b1b051 0 5 (182108026146858) box23830_13_gram25 box23830_13_gram26
private theorem box23830_13_gram24_checked : box23830_13_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram24_run box23830_13_gram24_left_eq box23830_13_gram24_right_eq box23830_13_gram25_checked box23830_13_gram26_checked

private def box23830_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram23_right.bind (run row23830Orientation.signs 18 0x94b064b0b69064907420738542539043703294b032404253904394b04351405154b1b051))).map Grid.toRows)
private def box23830_13_gram27_run0 : Option (Grid 12) := box23830_13_gram27_run0Rows.map Grid.ofRows
private theorem box23830_13_gram27_run0_eq : (box23830_13_gram23_right.bind (run row23830Orientation.signs 18 0x94b064b0b69064907420738542539043703294b032404253904394b04351405154b1b051)) = box23830_13_gram27_run0 := by decide +kernel

private theorem box23830_13_gram27_run : box23830_13_gram23_right.bind (run row23830Orientation.signs 18 0x94b064b0b69064907420738542539043703294b032404253904394b04351405154b1b051) = box23830_13_gram27_run0 :=
  box23830_13_gram27_run0_eq

private def box23830_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram27_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box23830_13_gram27_left : Option (Grid 12) := box23830_13_gram27_leftRows.map Grid.ofRows
private theorem box23830_13_gram27_left_eq : splitChild? row23830Orientation.signs box23830_13_gram27_run0 0 0 0 5 (182108026146858) false = box23830_13_gram27_left := by decide +kernel

private def box23830_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram27_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box23830_13_gram27_right : Option (Grid 12) := box23830_13_gram27_rightRows.map Grid.ofRows
private theorem box23830_13_gram27_right_eq : splitChild? row23830Orientation.signs box23830_13_gram27_run0 0 0 0 5 (182108026146858) true = box23830_13_gram27_right := by decide +kernel

private def box23830_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram27_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a27676a4607276427432703264b0b690649092407420321076a4425390434351b051405121505310))).map Grid.toRows)
private def box23830_13_gram28_run0 : Option (Grid 12) := box23830_13_gram28_run0Rows.map Grid.ofRows
private theorem box23830_13_gram28_run0_eq : (box23830_13_gram27_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a27676a4607276427432703264b0b690649092407420321076a4425390434351b051405121505310)) = box23830_13_gram28_run0 := by decide +kernel

private theorem box23830_13_gram28_run : box23830_13_gram27_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a27676a4607276427432703264b0b690649092407420321076a4425390434351b051405121505310) = box23830_13_gram28_run0 :=
  box23830_13_gram28_run0_eq

def box23830_13_gram28 : Tree 12 := .close 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a296a27676a4607276427432703264b0b690649092407420321076a4425390434351b051405121505310
private theorem box23830_13_gram28_checked : box23830_13_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram28_run (by decide +kernel)

private def box23830_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram27_right.bind (run row23830Orientation.signs 32 0xba74ba64b764ba62b762764264b0b690b640742064a774a6a296a27676a4425390436072705276427532743294b064b0b6906490924074203210738576a4425370539043753274324351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram29_run0 : Option (Grid 12) := box23830_13_gram29_run0Rows.map Grid.ofRows
private theorem box23830_13_gram29_run0_eq : (box23830_13_gram27_right.bind (run row23830Orientation.signs 32 0xba74ba64b764ba62b762764264b0b690b640742064a774a6a296a27676a4425390436072705276427532743294b064b0b6906490924074203210738576a4425370539043753274324351b251b051405121505310)) = box23830_13_gram29_run0 := by decide +kernel

private def box23830_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram29_run0.bind (run row23830Orientation.signs 10 0xba74ba64b764ba62b762764264b0b690b6407420))).map Grid.toRows)
private def box23830_13_gram29_run32 : Option (Grid 12) := box23830_13_gram29_run32Rows.map Grid.ofRows
private theorem box23830_13_gram29_run32_eq : (box23830_13_gram29_run0.bind (run row23830Orientation.signs 10 0xba74ba64b764ba62b762764264b0b690b6407420)) = box23830_13_gram29_run32 := by decide +kernel

private theorem box23830_13_gram29_run : box23830_13_gram27_right.bind (run row23830Orientation.signs 42 0xba74ba64b764ba62b762764264b0b690b640742064a774a6a296a27676a4425390436072705276427532743294b064b0b6906490924074203210738576a4425370539043753274324351b251b051405121505310) = box23830_13_gram29_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xba74ba64b764ba62b762764264b0b690b640742064a774a6a296a27676a4425390436072705276427532743294b064b0b6906490924074203210738576a4425370539043753274324351b251b051405121505310 box23830_13_gram29_run0_eq (box23830_13_gram29_run32_eq)

def box23830_13_gram29 : Tree 12 := .close 42 0xba74ba64b764ba62b762764264b0b690b640742064a774a6a296a27676a4425390436072705276427532743294b064b0b6906490924074203210738576a4425370539043753274324351b251b051405121505310
private theorem box23830_13_gram29_checked : box23830_13_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram29_run (by decide +kernel)

def box23830_13_gram27 : Tree 12 := .split 18 0x94b064b0b69064907420738542539043703294b032404253904394b04351405154b1b051 0 5 (182108026146858) box23830_13_gram28 box23830_13_gram29
private theorem box23830_13_gram27_checked : box23830_13_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram27_run box23830_13_gram27_left_eq box23830_13_gram27_right_eq box23830_13_gram28_checked box23830_13_gram29_checked

def box23830_13_gram23 : Tree 12 := .split 1 0x5310 1 11 (86893680194448) box23830_13_gram24 box23830_13_gram27
private theorem box23830_13_gram23_checked : box23830_13_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram23_run box23830_13_gram23_left_eq box23830_13_gram23_right_eq box23830_13_gram24_checked box23830_13_gram27_checked

def box23830_13_gram17 : Tree 12 := .split 1 0x54b1 0 5 (176737634209115) box23830_13_gram18 box23830_13_gram23
theorem box23830_13_gram17_checked : box23830_13_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram17_run box23830_13_gram17_left_eq box23830_13_gram17_right_eq box23830_13_gram18_checked box23830_13_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
