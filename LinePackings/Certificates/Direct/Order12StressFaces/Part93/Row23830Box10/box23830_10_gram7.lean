module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

/-! # Gram checks for row 23830 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram6_left.bind (run row23830Orientation.signs 5 0x73857032425132505310))).map Grid.toRows)
private def box23830_10_gram7_run0 : Option (Grid 12) := box23830_10_gram7_run0Rows.map Grid.ofRows
private theorem box23830_10_gram7_run0_eq : (box23830_10_gram6_left.bind (run row23830Orientation.signs 5 0x73857032425132505310)) = box23830_10_gram7_run0 := by decide +kernel

private theorem box23830_10_gram7_run : box23830_10_gram6_left.bind (run row23830Orientation.signs 5 0x73857032425132505310) = box23830_10_gram7_run0 :=
  box23830_10_gram7_run0_eq

private def box23830_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram7_run0 0 0 1 11 (80104302276107) false).map Grid.toRows)
private def box23830_10_gram7_left : Option (Grid 12) := box23830_10_gram7_leftRows.map Grid.ofRows
private theorem box23830_10_gram7_left_eq : splitChild? row23830Orientation.signs box23830_10_gram7_run0 0 0 1 11 (80104302276107) false = box23830_10_gram7_left := by decide +kernel

private def box23830_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram7_run0 0 0 1 11 (80104302276107) true).map Grid.toRows)
private def box23830_10_gram7_right : Option (Grid 12) := box23830_10_gram7_rightRows.map Grid.ofRows
private theorem box23830_10_gram7_right_eq : splitChild? row23830Orientation.signs box23830_10_gram7_run0 0 0 1 11 (80104302276107) true = box23830_10_gram7_right := by decide +kernel

private def box23830_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram7_left.bind (run row23830Orientation.signs 14 0x21303240425394b032404310425340514321b720425354b1b251b051))).map Grid.toRows)
private def box23830_10_gram8_run0 : Option (Grid 12) := box23830_10_gram8_run0Rows.map Grid.ofRows
private theorem box23830_10_gram8_run0_eq : (box23830_10_gram7_left.bind (run row23830Orientation.signs 14 0x21303240425394b032404310425340514321b720425354b1b251b051)) = box23830_10_gram8_run0 := by decide +kernel

private theorem box23830_10_gram8_run : box23830_10_gram7_left.bind (run row23830Orientation.signs 14 0x21303240425394b032404310425340514321b720425354b1b251b051) = box23830_10_gram8_run0 :=
  box23830_10_gram8_run0_eq

private def box23830_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram8_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram8_left : Option (Grid 12) := box23830_10_gram8_leftRows.map Grid.ofRows
private theorem box23830_10_gram8_left_eq : splitChild? row23830Orientation.signs box23830_10_gram8_run0 0 0 0 5 (175620698837816) false = box23830_10_gram8_left := by decide +kernel

private def box23830_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram8_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram8_right : Option (Grid 12) := box23830_10_gram8_rightRows.map Grid.ofRows
private theorem box23830_10_gram8_right_eq : splitChild? row23830Orientation.signs box23830_10_gram8_run0 0 0 0 5 (175620698837816) true = box23830_10_gram8_right := by decide +kernel

private def box23830_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram8_left.bind (run row23830Orientation.signs 32 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b094b064b0b69021307420321076a4425370539043753274327132b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310))).map Grid.toRows)
private def box23830_10_gram9_run0 : Option (Grid 12) := box23830_10_gram9_run0Rows.map Grid.ofRows
private theorem box23830_10_gram9_run0_eq : (box23830_10_gram8_left.bind (run row23830Orientation.signs 32 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b094b064b0b69021307420321076a4425370539043753274327132b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310)) = box23830_10_gram9_run0 := by decide +kernel

private def box23830_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram9_run0.bind (run row23830Orientation.signs 31 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b0))).map Grid.toRows)
private def box23830_10_gram9_run32 : Option (Grid 12) := box23830_10_gram9_run32Rows.map Grid.ofRows
private theorem box23830_10_gram9_run32_eq : (box23830_10_gram9_run0.bind (run row23830Orientation.signs 31 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b0)) = box23830_10_gram9_run32 := by decide +kernel

private theorem box23830_10_gram9_run : box23830_10_gram8_left.bind (run row23830Orientation.signs 63 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b094b064b0b69021307420321076a4425370539043753274327132b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310) = box23830_10_gram9_run32 :=
  run_from_eq row23830Orientation.signs 32 31 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b094b064b0b69021307420321076a4425370539043753274327132b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310 box23830_10_gram9_run0_eq (box23830_10_gram9_run32_eq)

def box23830_10_gram9 : Tree 12 := .close 63 0x906490436072704276b1b781432164b0b69064a771b674a676a46172607276b094b064b061b0b690742064a774a676a44253904360727432b781432176b094b064b0b69021307420321076a4425370539043753274327132b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310
private theorem box23830_10_gram9_checked : box23830_10_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram9_run (by decide +kernel)

private def box23830_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram8_right.bind (run row23830Orientation.signs 32 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a44253904376427532743271327032972194b064b091b0b6906490924032407420425390438642703294b064b0b6903240843071207385825342538053705390434351b051405121505310))).map Grid.toRows)
private def box23830_10_gram10_run0 : Option (Grid 12) := box23830_10_gram10_run0Rows.map Grid.ofRows
private theorem box23830_10_gram10_run0_eq : (box23830_10_gram8_right.bind (run row23830Orientation.signs 32 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a44253904376427532743271327032972194b064b091b0b6906490924032407420425390438642703294b064b0b6903240843071207385825342538053705390434351b051405121505310)) = box23830_10_gram10_run0 := by decide +kernel

private def box23830_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram10_run0.bind (run row23830Orientation.signs 32 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a442539043764275327432))).map Grid.toRows)
private def box23830_10_gram10_run32 : Option (Grid 12) := box23830_10_gram10_run32Rows.map Grid.ofRows
private theorem box23830_10_gram10_run32_eq : (box23830_10_gram10_run0.bind (run row23830Orientation.signs 32 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a442539043764275327432)) = box23830_10_gram10_run32 := by decide +kernel

private def box23830_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram10_run32.bind (run row23830Orientation.signs 18 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4))).map Grid.toRows)
private def box23830_10_gram10_run64 : Option (Grid 12) := box23830_10_gram10_run64Rows.map Grid.ofRows
private theorem box23830_10_gram10_run64_eq : (box23830_10_gram10_run32.bind (run row23830Orientation.signs 18 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4)) = box23830_10_gram10_run64 := by decide +kernel

private theorem box23830_10_gram10_run : box23830_10_gram8_right.bind (run row23830Orientation.signs 82 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a44253904376427532743271327032972194b064b091b0b6906490924032407420425390438642703294b064b0b6903240843071207385825342538053705390434351b051405121505310) = box23830_10_gram10_run64 :=
  run_from_eq row23830Orientation.signs 32 50 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a44253904376427532743271327032972194b064b091b0b6906490924032407420425390438642703294b064b0b6903240843071207385825342538053705390434351b051405121505310 box23830_10_gram10_run0_eq (run_from_eq row23830Orientation.signs 32 18 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a442539043764275327432 box23830_10_gram10_run32_eq (box23830_10_gram10_run64_eq))

def box23830_10_gram10 : Tree 12 := .close 82 0x964060b764a774a6b7867685867576a4657286b165b1b760742064a774a67685867576a4709465726172976286b165b197b061b0b690712064a774a676a49043867261727642b78194b064b0b6906490b7602130742074a676a44253904376427532743271327032972194b064b091b0b6906490924032407420425390438642703294b064b0b6903240843071207385825342538053705390434351b051405121505310
private theorem box23830_10_gram10_checked : box23830_10_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram10_run (by decide +kernel)

def box23830_10_gram8 : Tree 12 := .split 14 0x21303240425394b032404310425340514321b720425354b1b251b051 0 5 (175620698837816) box23830_10_gram9 box23830_10_gram10
private theorem box23830_10_gram8_checked : box23830_10_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram8_run box23830_10_gram8_left_eq box23830_10_gram8_right_eq box23830_10_gram9_checked box23830_10_gram10_checked

private def box23830_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram7_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_10_gram11_run0 : Option (Grid 12) := box23830_10_gram11_run0Rows.map Grid.ofRows
private theorem box23830_10_gram11_run0_eq : (box23830_10_gram7_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_10_gram11_run0 := by decide +kernel

private theorem box23830_10_gram11_run : box23830_10_gram7_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_10_gram11_run0 :=
  box23830_10_gram11_run0_eq

private def box23830_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram11_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram11_left : Option (Grid 12) := box23830_10_gram11_leftRows.map Grid.ofRows
private theorem box23830_10_gram11_left_eq : splitChild? row23830Orientation.signs box23830_10_gram11_run0 0 0 0 5 (175620698837816) false = box23830_10_gram11_left := by decide +kernel

private def box23830_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram11_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram11_right : Option (Grid 12) := box23830_10_gram11_rightRows.map Grid.ofRows
private theorem box23830_10_gram11_right_eq : splitChild? row23830Orientation.signs box23830_10_gram11_run0 0 0 0 5 (175620698837816) true = box23830_10_gram11_right := by decide +kernel

private def box23830_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram11_left.bind (run row23830Orientation.signs 32 0x738570537532738575324321321073854253753242514321213032107385425375324321213032102130321086b973857532425164b0b6902130431032107385b051405121505310))).map Grid.toRows)
private def box23830_10_gram12_run0 : Option (Grid 12) := box23830_10_gram12_run0Rows.map Grid.ofRows
private theorem box23830_10_gram12_run0_eq : (box23830_10_gram11_left.bind (run row23830Orientation.signs 32 0x738570537532738575324321321073854253753242514321213032107385425375324321213032102130321086b973857532425164b0b6902130431032107385b051405121505310)) = box23830_10_gram12_run0 := by decide +kernel

private def box23830_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram12_run0.bind (run row23830Orientation.signs 4 0x7385705375327385))).map Grid.toRows)
private def box23830_10_gram12_run32 : Option (Grid 12) := box23830_10_gram12_run32Rows.map Grid.ofRows
private theorem box23830_10_gram12_run32_eq : (box23830_10_gram12_run0.bind (run row23830Orientation.signs 4 0x7385705375327385)) = box23830_10_gram12_run32 := by decide +kernel

private theorem box23830_10_gram12_run : box23830_10_gram11_left.bind (run row23830Orientation.signs 36 0x738570537532738575324321321073854253753242514321213032107385425375324321213032102130321086b973857532425164b0b6902130431032107385b051405121505310) = box23830_10_gram12_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x738570537532738575324321321073854253753242514321213032107385425375324321213032102130321086b973857532425164b0b6902130431032107385b051405121505310 box23830_10_gram12_run0_eq (box23830_10_gram12_run32_eq)

private def box23830_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram12_run32 0 0 1 11 (85674160617293) false).map Grid.toRows)
private def box23830_10_gram12_left : Option (Grid 12) := box23830_10_gram12_leftRows.map Grid.ofRows
private theorem box23830_10_gram12_left_eq : splitChild? row23830Orientation.signs box23830_10_gram12_run32 0 0 1 11 (85674160617293) false = box23830_10_gram12_left := by decide +kernel

private def box23830_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram12_run32 0 0 1 11 (85674160617293) true).map Grid.toRows)
private def box23830_10_gram12_right : Option (Grid 12) := box23830_10_gram12_rightRows.map Grid.ofRows
private theorem box23830_10_gram12_right_eq : splitChild? row23830Orientation.signs box23830_10_gram12_run32 0 0 1 11 (85674160617293) true = box23830_10_gram12_right := by decide +kernel

private def box23830_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram12_left.bind (run row23830Orientation.signs 32 0x85767685867576a465b26572753286b185b164b0b690742064a774a6738576a44253815370539043607276527532743285b143514051432194b064b061b0b6907420738576a474534253815365b2753285b154b1b251b0517420))).map Grid.toRows)
private def box23830_10_gram13_run0 : Option (Grid 12) := box23830_10_gram13_run0Rows.map Grid.ofRows
private theorem box23830_10_gram13_run0_eq : (box23830_10_gram12_left.bind (run row23830Orientation.signs 32 0x85767685867576a465b26572753286b185b164b0b690742064a774a6738576a44253815370539043607276527532743285b143514051432194b064b061b0b6907420738576a474534253815365b2753285b154b1b251b0517420)) = box23830_10_gram13_run0 := by decide +kernel

private def box23830_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram13_run0.bind (run row23830Orientation.signs 13 0x85767685867576a465b26572753286b185b164b0b690742064a7))).map Grid.toRows)
private def box23830_10_gram13_run32 : Option (Grid 12) := box23830_10_gram13_run32Rows.map Grid.ofRows
private theorem box23830_10_gram13_run32_eq : (box23830_10_gram13_run0.bind (run row23830Orientation.signs 13 0x85767685867576a465b26572753286b185b164b0b690742064a7)) = box23830_10_gram13_run32 := by decide +kernel

private theorem box23830_10_gram13_run : box23830_10_gram12_left.bind (run row23830Orientation.signs 45 0x85767685867576a465b26572753286b185b164b0b690742064a774a6738576a44253815370539043607276527532743285b143514051432194b064b061b0b6907420738576a474534253815365b2753285b154b1b251b0517420) = box23830_10_gram13_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0x85767685867576a465b26572753286b185b164b0b690742064a774a6738576a44253815370539043607276527532743285b143514051432194b064b061b0b6907420738576a474534253815365b2753285b154b1b251b0517420 box23830_10_gram13_run0_eq (box23830_10_gram13_run32_eq)

def box23830_10_gram13 : Tree 12 := .close 45 0x85767685867576a465b26572753286b185b164b0b690742064a774a6738576a44253815370539043607276527532743285b143514051432194b064b061b0b6907420738576a474534253815365b2753285b154b1b251b0517420
private theorem box23830_10_gram13_checked : box23830_10_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram13_run (by decide +kernel)

private def box23830_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram12_right.bind (run row23830Orientation.signs 32 0x964064a774a676a49043607276527532432194b064b0b6907420431064a774a6738576a442537053904365b27652753285b143514051432194b064b0b690742073854253815365b285b154b1b251b051))).map Grid.toRows)
private def box23830_10_gram14_run0 : Option (Grid 12) := box23830_10_gram14_run0Rows.map Grid.ofRows
private theorem box23830_10_gram14_run0_eq : (box23830_10_gram12_right.bind (run row23830Orientation.signs 32 0x964064a774a676a49043607276527532432194b064b0b6907420431064a774a6738576a442537053904365b27652753285b143514051432194b064b0b690742073854253815365b285b154b1b251b051)) = box23830_10_gram14_run0 := by decide +kernel

private def box23830_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram14_run0.bind (run row23830Orientation.signs 8 0x964064a774a676a49043607276527532))).map Grid.toRows)
private def box23830_10_gram14_run32 : Option (Grid 12) := box23830_10_gram14_run32Rows.map Grid.ofRows
private theorem box23830_10_gram14_run32_eq : (box23830_10_gram14_run0.bind (run row23830Orientation.signs 8 0x964064a774a676a49043607276527532)) = box23830_10_gram14_run32 := by decide +kernel

private theorem box23830_10_gram14_run : box23830_10_gram12_right.bind (run row23830Orientation.signs 40 0x964064a774a676a49043607276527532432194b064b0b6907420431064a774a6738576a442537053904365b27652753285b143514051432194b064b0b690742073854253815365b285b154b1b251b051) = box23830_10_gram14_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x964064a774a676a49043607276527532432194b064b0b6907420431064a774a6738576a442537053904365b27652753285b143514051432194b064b0b690742073854253815365b285b154b1b251b051 box23830_10_gram14_run0_eq (box23830_10_gram14_run32_eq)

def box23830_10_gram14 : Tree 12 := .close 40 0x964064a774a676a49043607276527532432194b064b0b6907420431064a774a6738576a442537053904365b27652753285b143514051432194b064b0b690742073854253815365b285b154b1b251b051
private theorem box23830_10_gram14_checked : box23830_10_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram14_run (by decide +kernel)

def box23830_10_gram12 : Tree 12 := .split 36 0x738570537532738575324321321073854253753242514321213032107385425375324321213032102130321086b973857532425164b0b6902130431032107385b051405121505310 1 11 (85674160617293) box23830_10_gram13 box23830_10_gram14
private theorem box23830_10_gram12_checked : box23830_10_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram12_run box23830_10_gram12_left_eq box23830_10_gram12_right_eq box23830_10_gram13_checked box23830_10_gram14_checked

private def box23830_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram11_right.bind (run row23830Orientation.signs 13 0x904394b0904394b07053904394b032104351b051405121505310))).map Grid.toRows)
private def box23830_10_gram15_run0 : Option (Grid 12) := box23830_10_gram15_run0Rows.map Grid.ofRows
private theorem box23830_10_gram15_run0_eq : (box23830_10_gram11_right.bind (run row23830Orientation.signs 13 0x904394b0904394b07053904394b032104351b051405121505310)) = box23830_10_gram15_run0 := by decide +kernel

private theorem box23830_10_gram15_run : box23830_10_gram11_right.bind (run row23830Orientation.signs 13 0x904394b0904394b07053904394b032104351b051405121505310) = box23830_10_gram15_run0 :=
  box23830_10_gram15_run0_eq

private def box23830_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram15_run0 0 0 1 11 (85674160617293) false).map Grid.toRows)
private def box23830_10_gram15_left : Option (Grid 12) := box23830_10_gram15_leftRows.map Grid.ofRows
private theorem box23830_10_gram15_left_eq : splitChild? row23830Orientation.signs box23830_10_gram15_run0 0 0 1 11 (85674160617293) false = box23830_10_gram15_left := by decide +kernel

private def box23830_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram15_run0 0 0 1 11 (85674160617293) true).map Grid.toRows)
private def box23830_10_gram15_right : Option (Grid 12) := box23830_10_gram15_rightRows.map Grid.ofRows
private theorem box23830_10_gram15_right_eq : splitChild? row23830Orientation.signs box23830_10_gram15_run0 0 0 1 11 (85674160617293) true = box23830_10_gram15_right := by decide +kernel

private def box23830_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram15_left.bind (run row23830Orientation.signs 31 0xa094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a442539043764274324351405194b064b0b69032407420425354b1b051))).map Grid.toRows)
private def box23830_10_gram16_run0 : Option (Grid 12) := box23830_10_gram16_run0Rows.map Grid.ofRows
private theorem box23830_10_gram16_run0_eq : (box23830_10_gram15_left.bind (run row23830Orientation.signs 31 0xa094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a442539043764274324351405194b064b0b69032407420425354b1b051)) = box23830_10_gram16_run0 := by decide +kernel

private theorem box23830_10_gram16_run : box23830_10_gram15_left.bind (run row23830Orientation.signs 31 0xa094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a442539043764274324351405194b064b0b69032407420425354b1b051) = box23830_10_gram16_run0 :=
  box23830_10_gram16_run0_eq

def box23830_10_gram16 : Tree 12 := .close 31 0xa094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a442539043764274324351405194b064b0b69032407420425354b1b051
private theorem box23830_10_gram16_checked : box23830_10_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram16_run (by decide +kernel)

private def box23830_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram15_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264b0b69064a774a6a296a27676a49043764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_10_gram17_run0 : Option (Grid 12) := box23830_10_gram17_run0Rows.map Grid.ofRows
private theorem box23830_10_gram17_run0_eq : (box23830_10_gram15_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264b0b69064a774a6a296a27676a49043764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051)) = box23830_10_gram17_run0 := by decide +kernel

private def box23830_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram17_run0.bind (run row23830Orientation.signs 2 0x60a4a094))).map Grid.toRows)
private def box23830_10_gram17_run32 : Option (Grid 12) := box23830_10_gram17_run32Rows.map Grid.ofRows
private theorem box23830_10_gram17_run32_eq : (box23830_10_gram17_run0.bind (run row23830Orientation.signs 2 0x60a4a094)) = box23830_10_gram17_run32 := by decide +kernel

private theorem box23830_10_gram17_run : box23830_10_gram15_right.bind (run row23830Orientation.signs 34 0x60a4a0946094a964a07264b0b69064a774a6a296a27676a49043764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051) = box23830_10_gram17_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x60a4a0946094a964a07264b0b69064a774a6a296a27676a49043764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051 box23830_10_gram17_run0_eq (box23830_10_gram17_run32_eq)

def box23830_10_gram17 : Tree 12 := .close 34 0x60a4a0946094a964a07264b0b69064a774a6a296a27676a49043764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051
private theorem box23830_10_gram17_checked : box23830_10_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram17_run (by decide +kernel)

def box23830_10_gram15 : Tree 12 := .split 13 0x904394b0904394b07053904394b032104351b051405121505310 1 11 (85674160617293) box23830_10_gram16 box23830_10_gram17
private theorem box23830_10_gram15_checked : box23830_10_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram15_run box23830_10_gram15_left_eq box23830_10_gram15_right_eq box23830_10_gram16_checked box23830_10_gram17_checked

def box23830_10_gram11 : Tree 12 := .split 1 0x54b1 0 5 (175620698837816) box23830_10_gram12 box23830_10_gram15
private theorem box23830_10_gram11_checked : box23830_10_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram11_run box23830_10_gram11_left_eq box23830_10_gram11_right_eq box23830_10_gram12_checked box23830_10_gram15_checked

def box23830_10_gram7 : Tree 12 := .split 5 0x73857032425132505310 1 11 (80104302276107) box23830_10_gram8 box23830_10_gram11
theorem box23830_10_gram7_checked : box23830_10_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram7_run box23830_10_gram7_left_eq box23830_10_gram7_right_eq box23830_10_gram8_checked box23830_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
