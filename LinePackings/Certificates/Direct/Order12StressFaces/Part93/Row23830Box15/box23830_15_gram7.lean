module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_15_gram7_run : box23830_15_gram6_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram6_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram6_left

private def box23830_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram6_left 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box23830_15_gram7_left : Option (Grid 12) := box23830_15_gram7_leftRows.map Grid.ofRows
private theorem box23830_15_gram7_left_eq : splitChild? row23830Orientation.signs box23830_15_gram6_left 0 0 0 5 (177467398948010) false = box23830_15_gram7_left := by decide +kernel

private def box23830_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram6_left 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box23830_15_gram7_right : Option (Grid 12) := box23830_15_gram7_rightRows.map Grid.ofRows
private theorem box23830_15_gram7_right_eq : splitChild? row23830Orientation.signs box23830_15_gram6_left 0 0 0 5 (177467398948010) true = box23830_15_gram7_right := by decide +kernel

private def box23830_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram7_left.bind (run row23830Orientation.signs 17 0x321021303210738575327032213032107385213032102130b720b051325021505310))).map Grid.toRows)
private def box23830_15_gram8_run0 : Option (Grid 12) := box23830_15_gram8_run0Rows.map Grid.ofRows
private theorem box23830_15_gram8_run0_eq : (box23830_15_gram7_left.bind (run row23830Orientation.signs 17 0x321021303210738575327032213032107385213032102130b720b051325021505310)) = box23830_15_gram8_run0 := by decide +kernel

private theorem box23830_15_gram8_run : box23830_15_gram7_left.bind (run row23830Orientation.signs 17 0x321021303210738575327032213032107385213032102130b720b051325021505310) = box23830_15_gram8_run0 :=
  box23830_15_gram8_run0_eq

private def box23830_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram8_run0 0 0 1 11 (82433318673010) false).map Grid.toRows)
private def box23830_15_gram8_left : Option (Grid 12) := box23830_15_gram8_leftRows.map Grid.ofRows
private theorem box23830_15_gram8_left_eq : splitChild? row23830Orientation.signs box23830_15_gram8_run0 0 0 1 11 (82433318673010) false = box23830_15_gram8_left := by decide +kernel

private def box23830_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram8_run0 0 0 1 11 (82433318673010) true).map Grid.toRows)
private def box23830_15_gram8_right : Option (Grid 12) := box23830_15_gram8_rightRows.map Grid.ofRows
private theorem box23830_15_gram8_right_eq : splitChild? row23830Orientation.signs box23830_15_gram8_run0 0 0 1 11 (82433318673010) true = box23830_15_gram8_right := by decide +kernel

private def box23830_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram8_left.bind (run row23830Orientation.signs 19 0x94b0904394b042539043432194b04253904343214253432194b0425340514321425354b1b051))).map Grid.toRows)
private def box23830_15_gram9_run0 : Option (Grid 12) := box23830_15_gram9_run0Rows.map Grid.ofRows
private theorem box23830_15_gram9_run0_eq : (box23830_15_gram8_left.bind (run row23830Orientation.signs 19 0x94b0904394b042539043432194b04253904343214253432194b0425340514321425354b1b051)) = box23830_15_gram9_run0 := by decide +kernel

private theorem box23830_15_gram9_run : box23830_15_gram8_left.bind (run row23830Orientation.signs 19 0x94b0904394b042539043432194b04253904343214253432194b0425340514321425354b1b051) = box23830_15_gram9_run0 :=
  box23830_15_gram9_run0_eq

private def box23830_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram9_run0 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box23830_15_gram9_left : Option (Grid 12) := box23830_15_gram9_leftRows.map Grid.ofRows
private theorem box23830_15_gram9_left_eq : splitChild? row23830Orientation.signs box23830_15_gram9_run0 0 0 0 5 (172095489164438) false = box23830_15_gram9_left := by decide +kernel

private def box23830_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram9_run0 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box23830_15_gram9_right : Option (Grid 12) := box23830_15_gram9_rightRows.map Grid.ofRows
private theorem box23830_15_gram9_right_eq : splitChild? row23830Orientation.signs box23830_15_gram9_run0 0 0 0 5 (172095489164438) true = box23830_15_gram9_right := by decide +kernel

private def box23830_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram9_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23830_15_gram10_run0 : Option (Grid 12) := box23830_15_gram10_run0Rows.map Grid.ofRows
private theorem box23830_15_gram10_run0_eq : (box23830_15_gram9_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150)) = box23830_15_gram10_run0 := by decide +kernel

private theorem box23830_15_gram10_run : box23830_15_gram9_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150) = box23830_15_gram10_run0 :=
  box23830_15_gram10_run0_eq

def box23830_15_gram10 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23830_15_gram10_checked : box23830_15_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram10_run (by decide +kernel)

private def box23830_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram9_right.bind (run row23830Orientation.signs 32 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210738576a442539043705275327432b7814251432194b064b0b69064902130742071203210738542538053904370527532713243514251b0514051432121505310))).map Grid.toRows)
private def box23830_15_gram11_run0 : Option (Grid 12) := box23830_15_gram11_run0Rows.map Grid.ofRows
private theorem box23830_15_gram11_run0_eq : (box23830_15_gram9_right.bind (run row23830Orientation.signs 32 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210738576a442539043705275327432b7814251432194b064b0b69064902130742071203210738542538053904370527532713243514251b0514051432121505310)) = box23830_15_gram11_run0 := by decide +kernel

private def box23830_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram11_run0.bind (run row23830Orientation.signs 32 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210))).map Grid.toRows)
private def box23830_15_gram11_run32 : Option (Grid 12) := box23830_15_gram11_run32Rows.map Grid.ofRows
private theorem box23830_15_gram11_run32_eq : (box23830_15_gram11_run0.bind (run row23830Orientation.signs 32 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210)) = box23830_15_gram11_run32 := by decide +kernel

private def box23830_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram11_run32.bind (run row23830Orientation.signs 32 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b7627052753274327132))).map Grid.toRows)
private def box23830_15_gram11_run64 : Option (Grid 12) := box23830_15_gram11_run64Rows.map Grid.ofRows
private theorem box23830_15_gram11_run64_eq : (box23830_15_gram11_run32.bind (run row23830Orientation.signs 32 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b7627052753274327132)) = box23830_15_gram11_run64 := by decide +kernel

private def box23830_15_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram11_run64.bind (run row23830Orientation.signs 2 0x80768675))).map Grid.toRows)
private def box23830_15_gram11_run96 : Option (Grid 12) := box23830_15_gram11_run96Rows.map Grid.ofRows
private theorem box23830_15_gram11_run96_eq : (box23830_15_gram11_run64.bind (run row23830Orientation.signs 2 0x80768675)) = box23830_15_gram11_run96 := by decide +kernel

private theorem box23830_15_gram11_run : box23830_15_gram9_right.bind (run row23830Orientation.signs 98 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210738576a442539043705275327432b7814251432194b064b0b69064902130742071203210738542538053904370527532713243514251b0514051432121505310) = box23830_15_gram11_run96 :=
  run_from_eq row23830Orientation.signs 32 66 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210738576a442539043705275327432b7814251432194b064b0b69064902130742071203210738542538053904370527532713243514251b0514051432121505310 box23830_15_gram11_run0_eq (run_from_eq row23830Orientation.signs 32 34 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210 box23830_15_gram11_run32_eq (run_from_eq row23830Orientation.signs 32 2 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b7627052753274327132 box23830_15_gram11_run64_eq (box23830_15_gram11_run96_eq)))

def box23830_15_gram11 : Tree 12 := .close 98 0x80768675706576a465b265726072753286b176b18671b251732164b061b0b690b640213074207120321064a774a6738576a44253904361726072b762705275327432713276b1b781b251432194b064b0b690213074207120321064a7738576a442539043617260727052753274327132432176b094b064b0b69064902130742071203210738576a442539043705275327432b7814251432194b064b0b69064902130742071203210738542538053904370527532713243514251b0514051432121505310
private theorem box23830_15_gram11_checked : box23830_15_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram11_run (by decide +kernel)

def box23830_15_gram9 : Tree 12 := .split 19 0x94b0904394b042539043432194b04253904343214253432194b0425340514321425354b1b051 0 5 (172095489164438) box23830_15_gram10 box23830_15_gram11
private theorem box23830_15_gram9_checked : box23830_15_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram9_run box23830_15_gram9_left_eq box23830_15_gram9_right_eq box23830_15_gram10_checked box23830_15_gram11_checked

private def box23830_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram8_right.bind (run row23830Orientation.signs 2 0x64b054b1))).map Grid.toRows)
private def box23830_15_gram12_run0 : Option (Grid 12) := box23830_15_gram12_run0Rows.map Grid.ofRows
private theorem box23830_15_gram12_run0_eq : (box23830_15_gram8_right.bind (run row23830Orientation.signs 2 0x64b054b1)) = box23830_15_gram12_run0 := by decide +kernel

private theorem box23830_15_gram12_run : box23830_15_gram8_right.bind (run row23830Orientation.signs 2 0x64b054b1) = box23830_15_gram12_run0 :=
  box23830_15_gram12_run0_eq

private def box23830_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram12_run0 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box23830_15_gram12_left : Option (Grid 12) := box23830_15_gram12_leftRows.map Grid.ofRows
private theorem box23830_15_gram12_left_eq : splitChild? row23830Orientation.signs box23830_15_gram12_run0 0 0 0 5 (172095489164438) false = box23830_15_gram12_left := by decide +kernel

private def box23830_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram12_run0 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box23830_15_gram12_right : Option (Grid 12) := box23830_15_gram12_rightRows.map Grid.ofRows
private theorem box23830_15_gram12_right_eq : splitChild? row23830Orientation.signs box23830_15_gram12_run0 0 0 0 5 (172095489164438) true = box23830_15_gram12_right := by decide +kernel

private def box23830_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram12_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box23830_15_gram13_run0 : Option (Grid 12) := box23830_15_gram13_run0Rows.map Grid.ofRows
private theorem box23830_15_gram13_run0_eq : (box23830_15_gram12_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150)) = box23830_15_gram13_run0 := by decide +kernel

private theorem box23830_15_gram13_run : box23830_15_gram12_left.bind (run row23830Orientation.signs 7 0x3251532032512130532032102150) = box23830_15_gram13_run0 :=
  box23830_15_gram13_run0_eq

def box23830_15_gram13 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box23830_15_gram13_checked : box23830_15_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram13_run (by decide +kernel)

private def box23830_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram12_right.bind (run row23830Orientation.signs 32 0x321090437052753271327321432194b0b690213071203210738586939043635275324251432194b0634021303210738598b3b35143514251b051405121505310))).map Grid.toRows)
private def box23830_15_gram14_run0 : Option (Grid 12) := box23830_15_gram14_run0Rows.map Grid.ofRows
private theorem box23830_15_gram14_run0_eq : (box23830_15_gram12_right.bind (run row23830Orientation.signs 32 0x321090437052753271327321432194b0b690213071203210738586939043635275324251432194b0634021303210738598b3b35143514251b051405121505310)) = box23830_15_gram14_run0 := by decide +kernel

private theorem box23830_15_gram14_run : box23830_15_gram12_right.bind (run row23830Orientation.signs 32 0x321090437052753271327321432194b0b690213071203210738586939043635275324251432194b0634021303210738598b3b35143514251b051405121505310) = box23830_15_gram14_run0 :=
  box23830_15_gram14_run0_eq

private def box23830_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram14_run0 0 0 1 11 (87689013344951) false).map Grid.toRows)
private def box23830_15_gram14_left : Option (Grid 12) := box23830_15_gram14_leftRows.map Grid.ofRows
private theorem box23830_15_gram14_left_eq : splitChild? row23830Orientation.signs box23830_15_gram14_run0 0 0 1 11 (87689013344951) false = box23830_15_gram14_left := by decide +kernel

private def box23830_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram14_run0 0 0 1 11 (87689013344951) true).map Grid.toRows)
private def box23830_15_gram14_right : Option (Grid 12) := box23830_15_gram14_rightRows.map Grid.ofRows
private theorem box23830_15_gram14_right_eq : splitChild? row23830Orientation.signs box23830_15_gram14_run0 0 0 1 11 (87689013344951) true = box23830_15_gram14_right := by decide +kernel

private def box23830_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram14_left.bind (run row23830Orientation.signs 32 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0b69064a774a676a4904360727432432176b094b064b0b6906490742076a4425390437432435142514051432194b064b0b6907420425354b1b781b251b051b721))).map Grid.toRows)
private def box23830_15_gram15_run0 : Option (Grid 12) := box23830_15_gram15_run0Rows.map Grid.ofRows
private theorem box23830_15_gram15_run0_eq : (box23830_15_gram14_left.bind (run row23830Orientation.signs 32 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0b69064a774a676a4904360727432432176b094b064b0b6906490742076a4425390437432435142514051432194b064b0b6907420425354b1b781b251b051b721)) = box23830_15_gram15_run0 := by decide +kernel

private def box23830_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram15_run0.bind (run row23830Orientation.signs 20 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0))).map Grid.toRows)
private def box23830_15_gram15_run32 : Option (Grid 12) := box23830_15_gram15_run32Rows.map Grid.ofRows
private theorem box23830_15_gram15_run32_eq : (box23830_15_gram15_run0.bind (run row23830Orientation.signs 20 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0)) = box23830_15_gram15_run32 := by decide +kernel

private theorem box23830_15_gram15_run : box23830_15_gram14_left.bind (run row23830Orientation.signs 52 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0b69064a774a676a4904360727432432176b094b064b0b6906490742076a4425390437432435142514051432194b064b0b6907420425354b1b781b251b051b721) = box23830_15_gram15_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0b69064a774a676a4904360727432432176b094b064b0b6906490742076a4425390437432435142514051432194b064b0b6907420425354b1b781b251b051b721 box23830_15_gram15_run0_eq (box23830_15_gram15_run32_eq)

def box23830_15_gram15 : Tree 12 := .close 52 0x906490436072704276b1b7814321b690649064a771b674a676a4425361726072b76276b094b064b0b69064a774a676a4904360727432432176b094b064b0b6906490742076a4425390437432435142514051432194b064b0b6907420425354b1b781b251b051b721
private theorem box23830_15_gram15_checked : box23830_15_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram15_run (by decide +kernel)

private def box23830_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram14_right.bind (run row23830Orientation.signs 32 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a4904361726072765274328132432194b064b0b690742064a776a482534253904365b27652743285b1432194b064b0b69074204253904365b243514251405194b0b69054b18691b251b05191b061b0))).map Grid.toRows)
private def box23830_15_gram16_run0 : Option (Grid 12) := box23830_15_gram16_run0Rows.map Grid.ofRows
private theorem box23830_15_gram16_run0_eq : (box23830_15_gram14_right.bind (run row23830Orientation.signs 32 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a4904361726072765274328132432194b064b0b690742064a776a482534253904365b27652743285b1432194b064b0b69074204253904365b243514251405194b0b69054b18691b251b05191b061b0)) = box23830_15_gram16_run0 := by decide +kernel

private def box23830_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram16_run0.bind (run row23830Orientation.signs 22 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a49043617260727652743281324321))).map Grid.toRows)
private def box23830_15_gram16_run32 : Option (Grid 12) := box23830_15_gram16_run32Rows.map Grid.ofRows
private theorem box23830_15_gram16_run32_eq : (box23830_15_gram16_run0.bind (run row23830Orientation.signs 22 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a49043617260727652743281324321)) = box23830_15_gram16_run32 := by decide +kernel

private theorem box23830_15_gram16_run : box23830_15_gram14_right.bind (run row23830Orientation.signs 54 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a4904361726072765274328132432194b064b0b690742064a776a482534253904365b27652743285b1432194b064b0b69074204253904365b243514251405194b0b69054b18691b251b05191b061b0) = box23830_15_gram16_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a4904361726072765274328132432194b064b0b690742064a776a482534253904365b27652743285b1432194b064b0b69074204253904365b243514251405194b0b69054b18691b251b05191b061b0 box23830_15_gram16_run0_eq (box23830_15_gram16_run32_eq)

def box23830_15_gram16 : Tree 12 := .close 54 0x8176867576a465b261b265726172764286b185b164b0b69064a774a676a4904361726072765274328132432194b064b0b690742064a776a482534253904365b27652743285b1432194b064b0b69074204253904365b243514251405194b0b69054b18691b251b05191b061b0
private theorem box23830_15_gram16_checked : box23830_15_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram16_run (by decide +kernel)

def box23830_15_gram14 : Tree 12 := .split 32 0x321090437052753271327321432194b0b690213071203210738586939043635275324251432194b0634021303210738598b3b35143514251b051405121505310 1 11 (87689013344951) box23830_15_gram15 box23830_15_gram16
private theorem box23830_15_gram14_checked : box23830_15_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram14_run box23830_15_gram14_left_eq box23830_15_gram14_right_eq box23830_15_gram15_checked box23830_15_gram16_checked

def box23830_15_gram12 : Tree 12 := .split 2 0x64b054b1 0 5 (172095489164438) box23830_15_gram13 box23830_15_gram14
private theorem box23830_15_gram12_checked : box23830_15_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram12_run box23830_15_gram12_left_eq box23830_15_gram12_right_eq box23830_15_gram13_checked box23830_15_gram14_checked

def box23830_15_gram8 : Tree 12 := .split 17 0x321021303210738575327032213032107385213032102130b720b051325021505310 1 11 (82433318673010) box23830_15_gram9 box23830_15_gram12
private theorem box23830_15_gram8_checked : box23830_15_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram8_run box23830_15_gram8_left_eq box23830_15_gram8_right_eq box23830_15_gram9_checked box23830_15_gram12_checked

private def box23830_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram7_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_15_gram17_run0 : Option (Grid 12) := box23830_15_gram17_run0Rows.map Grid.ofRows
private theorem box23830_15_gram17_run0_eq : (box23830_15_gram7_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_15_gram17_run0 := by decide +kernel

private theorem box23830_15_gram17_run : box23830_15_gram7_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_15_gram17_run0 :=
  box23830_15_gram17_run0_eq

private def box23830_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram17_run0 0 0 1 11 (82433318673010) false).map Grid.toRows)
private def box23830_15_gram17_left : Option (Grid 12) := box23830_15_gram17_leftRows.map Grid.ofRows
private theorem box23830_15_gram17_left_eq : splitChild? row23830Orientation.signs box23830_15_gram17_run0 0 0 1 11 (82433318673010) false = box23830_15_gram17_left := by decide +kernel

private def box23830_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram17_run0 0 0 1 11 (82433318673010) true).map Grid.toRows)
private def box23830_15_gram17_right : Option (Grid 12) := box23830_15_gram17_rightRows.map Grid.ofRows
private theorem box23830_15_gram17_right_eq : splitChild? row23830Orientation.signs box23830_15_gram17_run0 0 0 1 11 (82433318673010) true = box23830_15_gram17_right := by decide +kernel

private def box23830_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram17_left.bind (run row23830Orientation.signs 10 0x94b09043703294b0324042534351405154b1b051))).map Grid.toRows)
private def box23830_15_gram18_run0 : Option (Grid 12) := box23830_15_gram18_run0Rows.map Grid.ofRows
private theorem box23830_15_gram18_run0_eq : (box23830_15_gram17_left.bind (run row23830Orientation.signs 10 0x94b09043703294b0324042534351405154b1b051)) = box23830_15_gram18_run0 := by decide +kernel

private theorem box23830_15_gram18_run : box23830_15_gram17_left.bind (run row23830Orientation.signs 10 0x94b09043703294b0324042534351405154b1b051) = box23830_15_gram18_run0 :=
  box23830_15_gram18_run0_eq

private def box23830_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram18_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23830_15_gram18_left : Option (Grid 12) := box23830_15_gram18_leftRows.map Grid.ofRows
private theorem box23830_15_gram18_left_eq : splitChild? row23830Orientation.signs box23830_15_gram18_run0 0 0 0 5 (182839308731581) false = box23830_15_gram18_left := by decide +kernel

private def box23830_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram18_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23830_15_gram18_right : Option (Grid 12) := box23830_15_gram18_rightRows.map Grid.ofRows
private theorem box23830_15_gram18_right_eq : splitChild? row23830Orientation.signs box23830_15_gram18_run0 0 0 0 5 (182839308731581) true = box23830_15_gram18_right := by decide +kernel

private def box23830_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram18_left.bind (run row23830Orientation.signs 32 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a4425390436072764275327432713294b064b0b690649032407420738576a4425390437052864275328432743294b064b0b690649032407420738582534253904375324351b251b051405121505310))).map Grid.toRows)
private def box23830_15_gram19_run0 : Option (Grid 12) := box23830_15_gram19_run0Rows.map Grid.ofRows
private theorem box23830_15_gram19_run0_eq : (box23830_15_gram18_left.bind (run row23830Orientation.signs 32 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a4425390436072764275327432713294b064b0b690649032407420738576a4425390437052864275328432743294b064b0b690649032407420738582534253904375324351b251b051405121505310)) = box23830_15_gram19_run0 := by decide +kernel

private def box23830_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram19_run0.bind (run row23830Orientation.signs 32 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a44253904360727642753274327132))).map Grid.toRows)
private def box23830_15_gram19_run32 : Option (Grid 12) := box23830_15_gram19_run32Rows.map Grid.ofRows
private theorem box23830_15_gram19_run32_eq : (box23830_15_gram19_run0.bind (run row23830Orientation.signs 32 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a44253904360727642753274327132)) = box23830_15_gram19_run32 := by decide +kernel

private def box23830_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram19_run32.bind (run row23830Orientation.signs 12 0x8176867576a46572617286b176b1654164b061b0b6907420))).map Grid.toRows)
private def box23830_15_gram19_run64 : Option (Grid 12) := box23830_15_gram19_run64Rows.map Grid.ofRows
private theorem box23830_15_gram19_run64_eq : (box23830_15_gram19_run32.bind (run row23830Orientation.signs 12 0x8176867576a46572617286b176b1654164b061b0b6907420)) = box23830_15_gram19_run64 := by decide +kernel

private theorem box23830_15_gram19_run : box23830_15_gram18_left.bind (run row23830Orientation.signs 76 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a4425390436072764275327432713294b064b0b690649032407420738576a4425390437052864275328432743294b064b0b690649032407420738582534253904375324351b251b051405121505310) = box23830_15_gram19_run64 :=
  run_from_eq row23830Orientation.signs 32 44 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a4425390436072764275327432713294b064b0b690649032407420738576a4425390437052864275328432743294b064b0b690649032407420738582534253904375324351b251b051405121505310 box23830_15_gram19_run0_eq (run_from_eq row23830Orientation.signs 32 12 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a44253904360727642753274327132 box23830_15_gram19_run32_eq (box23830_15_gram19_run64_eq))

def box23830_15_gram19 : Tree 12 := .close 76 0x8176867576a46572617286b176b1654164b061b0b690742064a774a676a461726072b762713276b164b0b69076a4904361726072b762705276427532732194b064b0b6907120738576a4425390436072764275327432713294b064b0b690649032407420738576a4425390437052864275328432743294b064b0b690649032407420738582534253904375324351b251b051405121505310
private theorem box23830_15_gram19_checked : box23830_15_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram19_run (by decide +kernel)

private def box23830_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram18_right.bind (run row23830Orientation.signs 32 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a4425390436072764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b690649032407420712073854253904375324351b251b051405121505310))).map Grid.toRows)
private def box23830_15_gram20_run0 : Option (Grid 12) := box23830_15_gram20_run0Rows.map Grid.ofRows
private theorem box23830_15_gram20_run0_eq : (box23830_15_gram18_right.bind (run row23830Orientation.signs 32 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a4425390436072764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b690649032407420712073854253904375324351b251b051405121505310)) = box23830_15_gram20_run0 := by decide +kernel

private def box23830_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram20_run0.bind (run row23830Orientation.signs 31 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a442539043607276427532))).map Grid.toRows)
private def box23830_15_gram20_run32 : Option (Grid 12) := box23830_15_gram20_run32Rows.map Grid.ofRows
private theorem box23830_15_gram20_run32_eq : (box23830_15_gram20_run0.bind (run row23830Orientation.signs 31 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a442539043607276427532)) = box23830_15_gram20_run32 := by decide +kernel

private theorem box23830_15_gram20_run : box23830_15_gram18_right.bind (run row23830Orientation.signs 63 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a4425390436072764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b690649032407420712073854253904375324351b251b051405121505310) = box23830_15_gram20_run32 :=
  run_from_eq row23830Orientation.signs 32 31 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a4425390436072764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b690649032407420712073854253904375324351b251b051405121505310 box23830_15_gram20_run0_eq (box23830_15_gram20_run32_eq)

def box23830_15_gram20 : Tree 12 := .close 63 0x76a476b1b78164b0b69064a771b674a676a461726072b762764264b0b690742064a774a676a460727052764264b0b690649076a4425390436072764275327432713294b064b0b690649032407420738576a44253904370527532743294b064b0b690649032407420712073854253904375324351b251b051405121505310
private theorem box23830_15_gram20_checked : box23830_15_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram20_run (by decide +kernel)

def box23830_15_gram18 : Tree 12 := .split 10 0x94b09043703294b0324042534351405154b1b051 0 5 (182839308731581) box23830_15_gram19 box23830_15_gram20
private theorem box23830_15_gram18_checked : box23830_15_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram18_run box23830_15_gram18_left_eq box23830_15_gram18_right_eq box23830_15_gram19_checked box23830_15_gram20_checked

private def box23830_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram17_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_15_gram21_run0 : Option (Grid 12) := box23830_15_gram21_run0Rows.map Grid.ofRows
private theorem box23830_15_gram21_run0_eq : (box23830_15_gram17_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_15_gram21_run0 := by decide +kernel

private theorem box23830_15_gram21_run : box23830_15_gram17_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_15_gram21_run0 :=
  box23830_15_gram21_run0_eq

private def box23830_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram21_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23830_15_gram21_left : Option (Grid 12) := box23830_15_gram21_leftRows.map Grid.ofRows
private theorem box23830_15_gram21_left_eq : splitChild? row23830Orientation.signs box23830_15_gram21_run0 0 0 0 5 (182839308731581) false = box23830_15_gram21_left := by decide +kernel

private def box23830_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram21_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23830_15_gram21_right : Option (Grid 12) := box23830_15_gram21_rightRows.map Grid.ofRows
private theorem box23830_15_gram21_right_eq : splitChild? row23830Orientation.signs box23830_15_gram21_run0 0 0 0 5 (182839308731581) true = box23830_15_gram21_right := by decide +kernel

private def box23830_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram21_left.bind (run row23830Orientation.signs 17 0x904386b9738570527532713294b0b6907120321070324351b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram22_run0 : Option (Grid 12) := box23830_15_gram22_run0Rows.map Grid.ofRows
private theorem box23830_15_gram22_run0_eq : (box23830_15_gram21_left.bind (run row23830Orientation.signs 17 0x904386b9738570527532713294b0b6907120321070324351b0514051325021505310)) = box23830_15_gram22_run0 := by decide +kernel

private theorem box23830_15_gram22_run : box23830_15_gram21_left.bind (run row23830Orientation.signs 17 0x904386b9738570527532713294b0b6907120321070324351b0514051325021505310) = box23830_15_gram22_run0 :=
  box23830_15_gram22_run0_eq

private def box23830_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram22_run0 0 0 1 11 (87689013344951) false).map Grid.toRows)
private def box23830_15_gram22_left : Option (Grid 12) := box23830_15_gram22_leftRows.map Grid.ofRows
private theorem box23830_15_gram22_left_eq : splitChild? row23830Orientation.signs box23830_15_gram22_run0 0 0 1 11 (87689013344951) false = box23830_15_gram22_left := by decide +kernel

private def box23830_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram22_run0 0 0 1 11 (87689013344951) true).map Grid.toRows)
private def box23830_15_gram22_right : Option (Grid 12) := box23830_15_gram22_rightRows.map Grid.ofRows
private theorem box23830_15_gram22_right_eq : splitChild? row23830Orientation.signs box23830_15_gram22_run0 0 0 1 11 (87689013344951) true = box23830_15_gram22_right := by decide +kernel

private def box23830_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram22_left.bind (run row23830Orientation.signs 32 0x76a476b164b0b690742064a774a676a4904361726072b76270527642753294b064b0b690742064a774a676a44253904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b251b051))).map Grid.toRows)
private def box23830_15_gram23_run0 : Option (Grid 12) := box23830_15_gram23_run0Rows.map Grid.ofRows
private theorem box23830_15_gram23_run0_eq : (box23830_15_gram22_left.bind (run row23830Orientation.signs 32 0x76a476b164b0b690742064a774a676a4904361726072b76270527642753294b064b0b690742064a774a676a44253904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b251b051)) = box23830_15_gram23_run0 := by decide +kernel

private def box23830_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram23_run0.bind (run row23830Orientation.signs 15 0x76a476b164b0b690742064a774a676a4904361726072b762705276427532))).map Grid.toRows)
private def box23830_15_gram23_run32 : Option (Grid 12) := box23830_15_gram23_run32Rows.map Grid.ofRows
private theorem box23830_15_gram23_run32_eq : (box23830_15_gram23_run0.bind (run row23830Orientation.signs 15 0x76a476b164b0b690742064a774a676a4904361726072b762705276427532)) = box23830_15_gram23_run32 := by decide +kernel

private theorem box23830_15_gram23_run : box23830_15_gram22_left.bind (run row23830Orientation.signs 47 0x76a476b164b0b690742064a774a676a4904361726072b76270527642753294b064b0b690742064a774a676a44253904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b251b051) = box23830_15_gram23_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0x76a476b164b0b690742064a774a676a4904361726072b76270527642753294b064b0b690742064a774a676a44253904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b251b051 box23830_15_gram23_run0_eq (box23830_15_gram23_run32_eq)

def box23830_15_gram23 : Tree 12 := .close 47 0x76a476b164b0b690742064a774a676a4904361726072b76270527642753294b064b0b690742064a774a676a44253904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b251b051
private theorem box23830_15_gram23_checked : box23830_15_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram23_run (by decide +kernel)

private def box23830_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram22_right.bind (run row23830Orientation.signs 32 0x8176867576a4764286b1654164b061b0b690b64064a774a676a49043657261726072764294b064b0b69064a774a676a490437642743294b064b0b69064907420425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_15_gram24_run0 : Option (Grid 12) := box23830_15_gram24_run0Rows.map Grid.ofRows
private theorem box23830_15_gram24_run0_eq : (box23830_15_gram22_right.bind (run row23830Orientation.signs 32 0x8176867576a4764286b1654164b061b0b690b64064a774a676a49043657261726072764294b064b0b69064a774a676a490437642743294b064b0b69064907420425390434351405194b054b1b051)) = box23830_15_gram24_run0 := by decide +kernel

private def box23830_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram24_run0.bind (run row23830Orientation.signs 7 0x8176867576a4764286b1654164b0))).map Grid.toRows)
private def box23830_15_gram24_run32 : Option (Grid 12) := box23830_15_gram24_run32Rows.map Grid.ofRows
private theorem box23830_15_gram24_run32_eq : (box23830_15_gram24_run0.bind (run row23830Orientation.signs 7 0x8176867576a4764286b1654164b0)) = box23830_15_gram24_run32 := by decide +kernel

private theorem box23830_15_gram24_run : box23830_15_gram22_right.bind (run row23830Orientation.signs 39 0x8176867576a4764286b1654164b061b0b690b64064a774a676a49043657261726072764294b064b0b69064a774a676a490437642743294b064b0b69064907420425390434351405194b054b1b051) = box23830_15_gram24_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x8176867576a4764286b1654164b061b0b690b64064a774a676a49043657261726072764294b064b0b69064a774a676a490437642743294b064b0b69064907420425390434351405194b054b1b051 box23830_15_gram24_run0_eq (box23830_15_gram24_run32_eq)

def box23830_15_gram24 : Tree 12 := .close 39 0x8176867576a4764286b1654164b061b0b690b64064a774a676a49043657261726072764294b064b0b69064a774a676a490437642743294b064b0b69064907420425390434351405194b054b1b051
private theorem box23830_15_gram24_checked : box23830_15_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram24_run (by decide +kernel)

def box23830_15_gram22 : Tree 12 := .split 17 0x904386b9738570527532713294b0b6907120321070324351b0514051325021505310 1 11 (87689013344951) box23830_15_gram23 box23830_15_gram24
private theorem box23830_15_gram22_checked : box23830_15_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram22_run box23830_15_gram22_left_eq box23830_15_gram22_right_eq box23830_15_gram23_checked box23830_15_gram24_checked

private def box23830_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram21_right.bind (run row23830Orientation.signs 23 0xb690649090437052753294b073859043753294b0904394b0712032107385753270324351b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram25_run0 : Option (Grid 12) := box23830_15_gram25_run0Rows.map Grid.ofRows
private theorem box23830_15_gram25_run0_eq : (box23830_15_gram21_right.bind (run row23830Orientation.signs 23 0xb690649090437052753294b073859043753294b0904394b0712032107385753270324351b0514051325021505310)) = box23830_15_gram25_run0 := by decide +kernel

private theorem box23830_15_gram25_run : box23830_15_gram21_right.bind (run row23830Orientation.signs 23 0xb690649090437052753294b073859043753294b0904394b0712032107385753270324351b0514051325021505310) = box23830_15_gram25_run0 :=
  box23830_15_gram25_run0_eq

private def box23830_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram25_run0 0 0 1 11 (87689013344951) false).map Grid.toRows)
private def box23830_15_gram25_left : Option (Grid 12) := box23830_15_gram25_leftRows.map Grid.ofRows
private theorem box23830_15_gram25_left_eq : splitChild? row23830Orientation.signs box23830_15_gram25_run0 0 0 1 11 (87689013344951) false = box23830_15_gram25_left := by decide +kernel

private def box23830_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram25_run0 0 0 1 11 (87689013344951) true).map Grid.toRows)
private def box23830_15_gram25_right : Option (Grid 12) := box23830_15_gram25_rightRows.map Grid.ofRows
private theorem box23830_15_gram25_right_eq : splitChild? row23830Orientation.signs box23830_15_gram25_run0 0 0 1 11 (87689013344951) true = box23830_15_gram25_right := by decide +kernel

private def box23830_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram25_left.bind (run row23830Orientation.signs 32 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0b6909240742064a774a6738576a442539043607276427532743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_15_gram26_run0 : Option (Grid 12) := box23830_15_gram26_run0Rows.map Grid.ofRows
private theorem box23830_15_gram26_run0_eq : (box23830_15_gram25_left.bind (run row23830Orientation.signs 32 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0b6909240742064a774a6738576a442539043607276427532743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b051)) = box23830_15_gram26_run0 := by decide +kernel

private def box23830_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram26_run0.bind (run row23830Orientation.signs 18 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0))).map Grid.toRows)
private def box23830_15_gram26_run32 : Option (Grid 12) := box23830_15_gram26_run32Rows.map Grid.ofRows
private theorem box23830_15_gram26_run32_eq : (box23830_15_gram26_run0.bind (run row23830Orientation.signs 18 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0)) = box23830_15_gram26_run32 := by decide +kernel

private theorem box23830_15_gram26_run : box23830_15_gram25_left.bind (run row23830Orientation.signs 50 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0b6909240742064a774a6738576a442539043607276427532743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b051) = box23830_15_gram26_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0b6909240742064a774a6738576a442539043607276427532743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b051 box23830_15_gram26_run0_eq (box23830_15_gram26_run32_eq)

def box23830_15_gram26 : Tree 12 := .close 50 0xa094a964a07294b064b0b69064a774a6a296a27676a49043607270527642753294b064b0b6909240742064a774a6738576a442539043607276427532743294b064b0b69064903240742076a44253904374324351405194b064b0b6907420425354b1b051
private theorem box23830_15_gram26_checked : box23830_15_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram26_run (by decide +kernel)

private def box23830_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram25_right.bind (run row23830Orientation.signs 32 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532713264b0b690924064a774a676a4904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b690742086b94253805354b1b051))).map Grid.toRows)
private def box23830_15_gram27_run0 : Option (Grid 12) := box23830_15_gram27_run0Rows.map Grid.ofRows
private theorem box23830_15_gram27_run0_eq : (box23830_15_gram25_right.bind (run row23830Orientation.signs 32 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532713264b0b690924064a774a676a4904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b690742086b94253805354b1b051)) = box23830_15_gram27_run0 := by decide +kernel

private def box23830_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram27_run0.bind (run row23830Orientation.signs 31 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532))).map Grid.toRows)
private def box23830_15_gram27_run32 : Option (Grid 12) := box23830_15_gram27_run32Rows.map Grid.ofRows
private theorem box23830_15_gram27_run32_eq : (box23830_15_gram27_run0.bind (run row23830Orientation.signs 31 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532)) = box23830_15_gram27_run32 := by decide +kernel

private theorem box23830_15_gram27_run : box23830_15_gram25_right.bind (run row23830Orientation.signs 63 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532713264b0b690924064a774a676a4904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b690742086b94253805354b1b051) = box23830_15_gram27_run32 :=
  run_from_eq row23830Orientation.signs 32 31 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532713264b0b690924064a774a676a4904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b690742086b94253805354b1b051 box23830_15_gram27_run0_eq (box23830_15_gram27_run32_eq)

def box23830_15_gram27 : Tree 12 := .close 63 0x8076867576a460a4a0947094a96497646572a0727562764286b16541972194b064b091b061b0b69064a774a6a296a27676a4617260729762705276427532713264b0b690924064a774a676a4904360727642743294b064b0b69064903240742076a44253904374324351405194b064b0b690742086b94253805354b1b051
private theorem box23830_15_gram27_checked : box23830_15_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram27_run (by decide +kernel)

def box23830_15_gram25 : Tree 12 := .split 23 0xb690649090437052753294b073859043753294b0904394b0712032107385753270324351b0514051325021505310 1 11 (87689013344951) box23830_15_gram26 box23830_15_gram27
private theorem box23830_15_gram25_checked : box23830_15_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram25_run box23830_15_gram25_left_eq box23830_15_gram25_right_eq box23830_15_gram26_checked box23830_15_gram27_checked

def box23830_15_gram21 : Tree 12 := .split 1 0x54b1 0 5 (182839308731581) box23830_15_gram22 box23830_15_gram25
private theorem box23830_15_gram21_checked : box23830_15_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram21_run box23830_15_gram21_left_eq box23830_15_gram21_right_eq box23830_15_gram22_checked box23830_15_gram25_checked

def box23830_15_gram17 : Tree 12 := .split 2 0x73855310 1 11 (82433318673010) box23830_15_gram18 box23830_15_gram21
private theorem box23830_15_gram17_checked : box23830_15_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram17_run box23830_15_gram17_left_eq box23830_15_gram17_right_eq box23830_15_gram18_checked box23830_15_gram21_checked

def box23830_15_gram7 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box23830_15_gram8 box23830_15_gram17
theorem box23830_15_gram7_checked : box23830_15_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram7_run box23830_15_gram7_left_eq box23830_15_gram7_right_eq box23830_15_gram8_checked box23830_15_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
