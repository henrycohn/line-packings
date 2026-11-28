module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram6_left.bind (run row23830Orientation.signs 4 0x7032425132505310))).map Grid.toRows)
private def box23830_11_gram7_run0 : Option (Grid 12) := box23830_11_gram7_run0Rows.map Grid.ofRows
private theorem box23830_11_gram7_run0_eq : (box23830_11_gram6_left.bind (run row23830Orientation.signs 4 0x7032425132505310)) = box23830_11_gram7_run0 := by decide +kernel

private theorem box23830_11_gram7_run : box23830_11_gram6_left.bind (run row23830Orientation.signs 4 0x7032425132505310) = box23830_11_gram7_run0 :=
  box23830_11_gram7_run0_eq

private def box23830_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram7_run0 0 0 1 11 (80576053334763) false).map Grid.toRows)
private def box23830_11_gram7_left : Option (Grid 12) := box23830_11_gram7_leftRows.map Grid.ofRows
private theorem box23830_11_gram7_left_eq : splitChild? row23830Orientation.signs box23830_11_gram7_run0 0 0 1 11 (80576053334763) false = box23830_11_gram7_left := by decide +kernel

private def box23830_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram7_run0 0 0 1 11 (80576053334763) true).map Grid.toRows)
private def box23830_11_gram7_right : Option (Grid 12) := box23830_11_gram7_rightRows.map Grid.ofRows
private theorem box23830_11_gram7_right_eq : splitChild? row23830Orientation.signs box23830_11_gram7_run0 0 0 1 11 (80576053334763) true = box23830_11_gram7_right := by decide +kernel

private def box23830_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram7_left.bind (run row23830Orientation.signs 12 0x21303240425332404310425384b1845140514321425354b1))).map Grid.toRows)
private def box23830_11_gram8_run0 : Option (Grid 12) := box23830_11_gram8_run0Rows.map Grid.ofRows
private theorem box23830_11_gram8_run0_eq : (box23830_11_gram7_left.bind (run row23830Orientation.signs 12 0x21303240425332404310425384b1845140514321425354b1)) = box23830_11_gram8_run0 := by decide +kernel

private theorem box23830_11_gram8_run : box23830_11_gram7_left.bind (run row23830Orientation.signs 12 0x21303240425332404310425384b1845140514321425354b1) = box23830_11_gram8_run0 :=
  box23830_11_gram8_run0_eq

private def box23830_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram8_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram8_left : Option (Grid 12) := box23830_11_gram8_leftRows.map Grid.ofRows
private theorem box23830_11_gram8_left_eq : splitChild? row23830Orientation.signs box23830_11_gram8_run0 0 0 0 5 (175995856655868) false = box23830_11_gram8_left := by decide +kernel

private def box23830_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram8_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram8_right : Option (Grid 12) := box23830_11_gram8_rightRows.map Grid.ofRows
private theorem box23830_11_gram8_right_eq : splitChild? row23830Orientation.signs box23830_11_gram8_run0 0 0 0 5 (175995856655868) true = box23830_11_gram8_right := by decide +kernel

private def box23830_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram8_left.bind (run row23830Orientation.signs 32 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a48253425370539043864275327432b781432194b064b0b69064902130742071203210738542537053904375327132432194b021303210738542534351b051405121505310))).map Grid.toRows)
private def box23830_11_gram9_run0 : Option (Grid 12) := box23830_11_gram9_run0Rows.map Grid.ofRows
private theorem box23830_11_gram9_run0_eq : (box23830_11_gram8_left.bind (run row23830Orientation.signs 32 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a48253425370539043864275327432b781432194b064b0b69064902130742071203210738542537053904375327132432194b021303210738542534351b051405121505310)) = box23830_11_gram9_run0 := by decide +kernel

private def box23830_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram9_run0.bind (run row23830Orientation.signs 32 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a482534253))).map Grid.toRows)
private def box23830_11_gram9_run32 : Option (Grid 12) := box23830_11_gram9_run32Rows.map Grid.ofRows
private theorem box23830_11_gram9_run32_eq : (box23830_11_gram9_run0.bind (run row23830Orientation.signs 32 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a482534253)) = box23830_11_gram9_run32 := by decide +kernel

private def box23830_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram9_run32.bind (run row23830Orientation.signs 12 0x964060b764a774a6b78676858675b76576a465b265727532))).map Grid.toRows)
private def box23830_11_gram9_run64 : Option (Grid 12) := box23830_11_gram9_run64Rows.map Grid.ofRows
private theorem box23830_11_gram9_run64_eq : (box23830_11_gram9_run32.bind (run row23830Orientation.signs 12 0x964060b764a774a6b78676858675b76576a465b265727532)) = box23830_11_gram9_run64 := by decide +kernel

private theorem box23830_11_gram9_run : box23830_11_gram8_left.bind (run row23830Orientation.signs 76 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a48253425370539043864275327432b781432194b064b0b69064902130742071203210738542537053904375327132432194b021303210738542534351b051405121505310) = box23830_11_gram9_run64 :=
  run_from_eq row23830Orientation.signs 32 44 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a48253425370539043864275327432b781432194b064b0b69064902130742071203210738542537053904375327132432194b021303210738542534351b051405121505310 box23830_11_gram9_run0_eq (run_from_eq row23830Orientation.signs 32 12 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a482534253 box23830_11_gram9_run32_eq (box23830_11_gram9_run64_eq))

def box23830_11_gram9 : Tree 12 := .close 76 0x964060b764a774a6b78676858675b76576a465b26572753286b164b061b0b690742064a774a6738576a4425370539043867261726072753274327132b251432176b094b064b0b6906490213074203210738576a48253425370539043864275327432b781432194b064b0b69064902130742071203210738542537053904375327132432194b021303210738542534351b051405121505310
private theorem box23830_11_gram9_checked : box23830_11_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram9_run (by decide +kernel)

private def box23830_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram8_right.bind (run row23830Orientation.signs 32 0x76a464b0b6906490904394b090437432703294b02130742071207385425390437532703294b0324021307385425390438642753294b064b0b69032407385425390434351b051405121505310))).map Grid.toRows)
private def box23830_11_gram10_run0 : Option (Grid 12) := box23830_11_gram10_run0Rows.map Grid.ofRows
private theorem box23830_11_gram10_run0_eq : (box23830_11_gram8_right.bind (run row23830Orientation.signs 32 0x76a464b0b6906490904394b090437432703294b02130742071207385425390437532703294b0324021307385425390438642753294b064b0b69032407385425390434351b051405121505310)) = box23830_11_gram10_run0 := by decide +kernel

private def box23830_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram10_run0.bind (run row23830Orientation.signs 6 0x76a464b0b6906490904394b0))).map Grid.toRows)
private def box23830_11_gram10_run32 : Option (Grid 12) := box23830_11_gram10_run32Rows.map Grid.ofRows
private theorem box23830_11_gram10_run32_eq : (box23830_11_gram10_run0.bind (run row23830Orientation.signs 6 0x76a464b0b6906490904394b0)) = box23830_11_gram10_run32 := by decide +kernel

private theorem box23830_11_gram10_run : box23830_11_gram8_right.bind (run row23830Orientation.signs 38 0x76a464b0b6906490904394b090437432703294b02130742071207385425390437532703294b0324021307385425390438642753294b064b0b69032407385425390434351b051405121505310) = box23830_11_gram10_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x76a464b0b6906490904394b090437432703294b02130742071207385425390437532703294b0324021307385425390438642753294b064b0b69032407385425390434351b051405121505310 box23830_11_gram10_run0_eq (box23830_11_gram10_run32_eq)

private def box23830_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram10_run32 0 0 1 11 (75068045041796) false).map Grid.toRows)
private def box23830_11_gram10_left : Option (Grid 12) := box23830_11_gram10_leftRows.map Grid.ofRows
private theorem box23830_11_gram10_left_eq : splitChild? row23830Orientation.signs box23830_11_gram10_run32 0 0 1 11 (75068045041796) false = box23830_11_gram10_left := by decide +kernel

private def box23830_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram10_run32 0 0 1 11 (75068045041796) true).map Grid.toRows)
private def box23830_11_gram10_right : Option (Grid 12) := box23830_11_gram10_rightRows.map Grid.ofRows
private theorem box23830_11_gram10_right_eq : splitChild? row23830Orientation.signs box23830_11_gram10_run32 0 0 1 11 (75068045041796) true = box23830_11_gram10_right := by decide +kernel

private def box23830_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram10_left.bind (run row23830Orientation.signs 20 0x76a4764264b0b690742064a774a676a442539043607276424351405194b064b0b690425354b1b051))).map Grid.toRows)
private def box23830_11_gram11_run0 : Option (Grid 12) := box23830_11_gram11_run0Rows.map Grid.ofRows
private theorem box23830_11_gram11_run0_eq : (box23830_11_gram10_left.bind (run row23830Orientation.signs 20 0x76a4764264b0b690742064a774a676a442539043607276424351405194b064b0b690425354b1b051)) = box23830_11_gram11_run0 := by decide +kernel

private theorem box23830_11_gram11_run : box23830_11_gram10_left.bind (run row23830Orientation.signs 20 0x76a4764264b0b690742064a774a676a442539043607276424351405194b064b0b690425354b1b051) = box23830_11_gram11_run0 :=
  box23830_11_gram11_run0_eq

def box23830_11_gram11 : Tree 12 := .close 20 0x76a4764264b0b690742064a774a676a442539043607276424351405194b064b0b690425354b1b051
private theorem box23830_11_gram11_checked : box23830_11_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram11_run (by decide +kernel)

private def box23830_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram10_right.bind (run row23830Orientation.signs 32 0xb690b64060b764a774a6b786867576a490436572b7627642753286b165b194b064b061b0b690b7603240742064a774a676a4425390438672617276427432713270324351405194b064b0b690324074208253425385b154b1b251b051))).map Grid.toRows)
private def box23830_11_gram12_run0 : Option (Grid 12) := box23830_11_gram12_run0Rows.map Grid.ofRows
private theorem box23830_11_gram12_run0_eq : (box23830_11_gram10_right.bind (run row23830Orientation.signs 32 0xb690b64060b764a774a6b786867576a490436572b7627642753286b165b194b064b061b0b690b7603240742064a774a676a4425390438672617276427432713270324351405194b064b0b690324074208253425385b154b1b251b051)) = box23830_11_gram12_run0 := by decide +kernel

private def box23830_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram12_run0.bind (run row23830Orientation.signs 14 0xb690b64060b764a774a6b786867576a490436572b7627642753286b1))).map Grid.toRows)
private def box23830_11_gram12_run32 : Option (Grid 12) := box23830_11_gram12_run32Rows.map Grid.ofRows
private theorem box23830_11_gram12_run32_eq : (box23830_11_gram12_run0.bind (run row23830Orientation.signs 14 0xb690b64060b764a774a6b786867576a490436572b7627642753286b1)) = box23830_11_gram12_run32 := by decide +kernel

private theorem box23830_11_gram12_run : box23830_11_gram10_right.bind (run row23830Orientation.signs 46 0xb690b64060b764a774a6b786867576a490436572b7627642753286b165b194b064b061b0b690b7603240742064a774a676a4425390438672617276427432713270324351405194b064b0b690324074208253425385b154b1b251b051) = box23830_11_gram12_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0xb690b64060b764a774a6b786867576a490436572b7627642753286b165b194b064b061b0b690b7603240742064a774a676a4425390438672617276427432713270324351405194b064b0b690324074208253425385b154b1b251b051 box23830_11_gram12_run0_eq (box23830_11_gram12_run32_eq)

def box23830_11_gram12 : Tree 12 := .close 46 0xb690b64060b764a774a6b786867576a490436572b7627642753286b165b194b064b061b0b690b7603240742064a774a676a4425390438672617276427432713270324351405194b064b0b690324074208253425385b154b1b251b051
private theorem box23830_11_gram12_checked : box23830_11_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram12_run (by decide +kernel)

def box23830_11_gram10 : Tree 12 := .split 38 0x76a464b0b6906490904394b090437432703294b02130742071207385425390437532703294b0324021307385425390438642753294b064b0b69032407385425390434351b051405121505310 1 11 (75068045041796) box23830_11_gram11 box23830_11_gram12
private theorem box23830_11_gram10_checked : box23830_11_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram10_run box23830_11_gram10_left_eq box23830_11_gram10_right_eq box23830_11_gram11_checked box23830_11_gram12_checked

def box23830_11_gram8 : Tree 12 := .split 12 0x21303240425332404310425384b1845140514321425354b1 0 5 (175995856655868) box23830_11_gram9 box23830_11_gram10
private theorem box23830_11_gram8_checked : box23830_11_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram8_run box23830_11_gram8_left_eq box23830_11_gram8_right_eq box23830_11_gram9_checked box23830_11_gram10_checked

private def box23830_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram7_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_11_gram13_run0 : Option (Grid 12) := box23830_11_gram13_run0Rows.map Grid.ofRows
private theorem box23830_11_gram13_run0_eq : (box23830_11_gram7_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_11_gram13_run0 := by decide +kernel

private theorem box23830_11_gram13_run : box23830_11_gram7_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_11_gram13_run0 :=
  box23830_11_gram13_run0_eq

private def box23830_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram13_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram13_left : Option (Grid 12) := box23830_11_gram13_leftRows.map Grid.ofRows
private theorem box23830_11_gram13_left_eq : splitChild? row23830Orientation.signs box23830_11_gram13_run0 0 0 0 5 (175995856655868) false = box23830_11_gram13_left := by decide +kernel

private def box23830_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram13_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram13_right : Option (Grid 12) := box23830_11_gram13_rightRows.map Grid.ofRows
private theorem box23830_11_gram13_right_eq : splitChild? row23830Orientation.signs box23830_11_gram13_run0 0 0 0 5 (175995856655868) true = box23830_11_gram13_right := by decide +kernel

private def box23830_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram13_left.bind (run row23830Orientation.signs 27 0x7120321073857532713243212130321073854253705375324321213032107385213032102130b720431032104251b051405121505310))).map Grid.toRows)
private def box23830_11_gram14_run0 : Option (Grid 12) := box23830_11_gram14_run0Rows.map Grid.ofRows
private theorem box23830_11_gram14_run0_eq : (box23830_11_gram13_left.bind (run row23830Orientation.signs 27 0x7120321073857532713243212130321073854253705375324321213032107385213032102130b720431032104251b051405121505310)) = box23830_11_gram14_run0 := by decide +kernel

private theorem box23830_11_gram14_run : box23830_11_gram13_left.bind (run row23830Orientation.signs 27 0x7120321073857532713243212130321073854253705375324321213032107385213032102130b720431032104251b051405121505310) = box23830_11_gram14_run0 :=
  box23830_11_gram14_run0_eq

private def box23830_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram14_run0 0 0 1 11 (86084061627729) false).map Grid.toRows)
private def box23830_11_gram14_left : Option (Grid 12) := box23830_11_gram14_leftRows.map Grid.ofRows
private theorem box23830_11_gram14_left_eq : splitChild? row23830Orientation.signs box23830_11_gram14_run0 0 0 1 11 (86084061627729) false = box23830_11_gram14_left := by decide +kernel

private def box23830_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram14_run0 0 0 1 11 (86084061627729) true).map Grid.toRows)
private def box23830_11_gram14_right : Option (Grid 12) := box23830_11_gram14_rightRows.map Grid.ofRows
private theorem box23830_11_gram14_right_eq : splitChild? row23830Orientation.signs box23830_11_gram14_run0 0 0 1 11 (86084061627729) true = box23830_11_gram14_right := by decide +kernel

private def box23830_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram14_left.bind (run row23830Orientation.signs 32 0x76a476b064b0b690742064a774a676a4425370539043607275327432432176b094b064b0b69074204310738576a44253705390437532743243514051432194b064b0b6907420738542537053753285b154b1b781b051))).map Grid.toRows)
private def box23830_11_gram15_run0 : Option (Grid 12) := box23830_11_gram15_run0Rows.map Grid.ofRows
private theorem box23830_11_gram15_run0_eq : (box23830_11_gram14_left.bind (run row23830Orientation.signs 32 0x76a476b064b0b690742064a774a676a4425370539043607275327432432176b094b064b0b69074204310738576a44253705390437532743243514051432194b064b0b6907420738542537053753285b154b1b781b051)) = box23830_11_gram15_run0 := by decide +kernel

private def box23830_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram15_run0.bind (run row23830Orientation.signs 11 0x76a476b064b0b690742064a774a676a4425370539043))).map Grid.toRows)
private def box23830_11_gram15_run32 : Option (Grid 12) := box23830_11_gram15_run32Rows.map Grid.ofRows
private theorem box23830_11_gram15_run32_eq : (box23830_11_gram15_run0.bind (run row23830Orientation.signs 11 0x76a476b064b0b690742064a774a676a4425370539043)) = box23830_11_gram15_run32 := by decide +kernel

private theorem box23830_11_gram15_run : box23830_11_gram14_left.bind (run row23830Orientation.signs 43 0x76a476b064b0b690742064a774a676a4425370539043607275327432432176b094b064b0b69074204310738576a44253705390437532743243514051432194b064b0b6907420738542537053753285b154b1b781b051) = box23830_11_gram15_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x76a476b064b0b690742064a774a676a4425370539043607275327432432176b094b064b0b69074204310738576a44253705390437532743243514051432194b064b0b6907420738542537053753285b154b1b781b051 box23830_11_gram15_run0_eq (box23830_11_gram15_run32_eq)

def box23830_11_gram15 : Tree 12 := .close 43 0x76a476b064b0b690742064a774a676a4425370539043607275327432432176b094b064b0b69074204310738576a44253705390437532743243514051432194b064b0b6907420738542537053753285b154b1b781b051
private theorem box23830_11_gram15_checked : box23830_11_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram15_run (by decide +kernel)

private def box23830_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram14_right.bind (run row23830Orientation.signs 32 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b26072765275327432432194b064b0b69074204310738576a442537053904365b275327432435142514051432194b064b0b6907420b21073854253753285b154b1b251b051))).map Grid.toRows)
private def box23830_11_gram16_run0 : Option (Grid 12) := box23830_11_gram16_run0Rows.map Grid.ofRows
private theorem box23830_11_gram16_run0_eq : (box23830_11_gram14_right.bind (run row23830Orientation.signs 32 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b26072765275327432432194b064b0b69074204310738576a442537053904365b275327432435142514051432194b064b0b6907420b21073854253753285b154b1b251b051)) = box23830_11_gram16_run0 := by decide +kernel

private def box23830_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram16_run0.bind (run row23830Orientation.signs 25 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b260727652))).map Grid.toRows)
private def box23830_11_gram16_run32 : Option (Grid 12) := box23830_11_gram16_run32Rows.map Grid.ofRows
private theorem box23830_11_gram16_run32_eq : (box23830_11_gram16_run0.bind (run row23830Orientation.signs 25 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b260727652)) = box23830_11_gram16_run32 := by decide +kernel

private theorem box23830_11_gram16_run : box23830_11_gram14_right.bind (run row23830Orientation.signs 57 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b26072765275327432432194b064b0b69074204310738576a442537053904365b275327432435142514051432194b064b0b6907420b21073854253753285b154b1b251b051) = box23830_11_gram16_run32 :=
  run_from_eq row23830Orientation.signs 32 25 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b26072765275327432432194b064b0b69074204310738576a442537053904365b275327432435142514051432194b064b0b6907420b21073854253753285b154b1b251b051 box23830_11_gram16_run0_eq (box23830_11_gram16_run32_eq)

def box23830_11_gram16 : Tree 12 := .close 57 0x906490436042432194b064b0b69064a774a676a4425360727652753264b0b69064a774a6738576a47053904365b26072765275327432432194b064b0b69074204310738576a442537053904365b275327432435142514051432194b064b0b6907420b21073854253753285b154b1b251b051
private theorem box23830_11_gram16_checked : box23830_11_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram16_run (by decide +kernel)

def box23830_11_gram14 : Tree 12 := .split 27 0x7120321073857532713243212130321073854253705375324321213032107385213032102130b720431032104251b051405121505310 1 11 (86084061627729) box23830_11_gram15 box23830_11_gram16
private theorem box23830_11_gram14_checked : box23830_11_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram14_run box23830_11_gram14_left_eq box23830_11_gram14_right_eq box23830_11_gram15_checked box23830_11_gram16_checked

private def box23830_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram13_right.bind (run row23830Orientation.signs 17 0x904394b071207053904394b08430b7203210738580b14351b251b051405121505310))).map Grid.toRows)
private def box23830_11_gram17_run0 : Option (Grid 12) := box23830_11_gram17_run0Rows.map Grid.ofRows
private theorem box23830_11_gram17_run0_eq : (box23830_11_gram13_right.bind (run row23830Orientation.signs 17 0x904394b071207053904394b08430b7203210738580b14351b251b051405121505310)) = box23830_11_gram17_run0 := by decide +kernel

private theorem box23830_11_gram17_run : box23830_11_gram13_right.bind (run row23830Orientation.signs 17 0x904394b071207053904394b08430b7203210738580b14351b251b051405121505310) = box23830_11_gram17_run0 :=
  box23830_11_gram17_run0_eq

private def box23830_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram17_run0 0 0 1 11 (86084061627729) false).map Grid.toRows)
private def box23830_11_gram17_left : Option (Grid 12) := box23830_11_gram17_leftRows.map Grid.ofRows
private theorem box23830_11_gram17_left_eq : splitChild? row23830Orientation.signs box23830_11_gram17_run0 0 0 1 11 (86084061627729) false = box23830_11_gram17_left := by decide +kernel

private def box23830_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram17_run0 0 0 1 11 (86084061627729) true).map Grid.toRows)
private def box23830_11_gram17_right : Option (Grid 12) := box23830_11_gram17_rightRows.map Grid.ofRows
private theorem box23830_11_gram17_right_eq : splitChild? row23830Orientation.signs box23830_11_gram17_run0 0 0 1 11 (86084061627729) true = box23830_11_gram17_right := by decide +kernel

private def box23830_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram17_left.bind (run row23830Orientation.signs 32 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a44253904386727642753274327132703294b064b0b690649032402130742076a482534253904386424351405194b064b0b69074207385425385b184b154b1b051))).map Grid.toRows)
private def box23830_11_gram18_run0 : Option (Grid 12) := box23830_11_gram18_run0Rows.map Grid.ofRows
private theorem box23830_11_gram18_run0_eq : (box23830_11_gram17_left.bind (run row23830Orientation.signs 32 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a44253904386727642753274327132703294b064b0b690649032402130742076a482534253904386424351405194b064b0b69074207385425385b184b154b1b051)) = box23830_11_gram18_run0 := by decide +kernel

private def box23830_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram18_run0.bind (run row23830Orientation.signs 18 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a4))).map Grid.toRows)
private def box23830_11_gram18_run32 : Option (Grid 12) := box23830_11_gram18_run32Rows.map Grid.ofRows
private theorem box23830_11_gram18_run32_eq : (box23830_11_gram18_run0.bind (run row23830Orientation.signs 18 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a4)) = box23830_11_gram18_run32 := by decide +kernel

private theorem box23830_11_gram18_run : box23830_11_gram17_left.bind (run row23830Orientation.signs 50 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a44253904386727642753274327132703294b064b0b690649032402130742076a482534253904386424351405194b064b0b69074207385425385b184b154b1b051) = box23830_11_gram18_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a44253904386727642753274327132703294b064b0b690649032402130742076a482534253904386424351405194b064b0b69074207385425385b184b154b1b051 box23830_11_gram18_run0_eq (box23830_11_gram18_run32_eq)

def box23830_11_gram18 : Tree 12 := .close 50 0x71b6b786867576a46572617286b165b1b78164b061b0b69021307420712064a774a676a44253904386727642753274327132703294b064b0b690649032402130742076a482534253904386424351405194b064b0b69074207385425385b184b154b1b051
private theorem box23830_11_gram18_checked : box23830_11_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram18_run (by decide +kernel)

private def box23830_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram17_right.bind (run row23830Orientation.signs 32 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b690742064a774a676a442539043764274327132869194b064b091b061b0b69064903240742098b34253904386424351405194b064b0b6908253425384b154b1b351b051))).map Grid.toRows)
private def box23830_11_gram19_run0 : Option (Grid 12) := box23830_11_gram19_run0Rows.map Grid.ofRows
private theorem box23830_11_gram19_run0_eq : (box23830_11_gram17_right.bind (run row23830Orientation.signs 32 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b690742064a774a676a442539043764274327132869194b064b091b061b0b69064903240742098b34253904386424351405194b064b0b6908253425384b154b1b351b051)) = box23830_11_gram19_run0 := by decide +kernel

private def box23830_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram19_run0.bind (run row23830Orientation.signs 17 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b6907420))).map Grid.toRows)
private def box23830_11_gram19_run32 : Option (Grid 12) := box23830_11_gram19_run32Rows.map Grid.ofRows
private theorem box23830_11_gram19_run32_eq : (box23830_11_gram19_run0.bind (run row23830Orientation.signs 17 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b6907420)) = box23830_11_gram19_run32 := by decide +kernel

private theorem box23830_11_gram19_run : box23830_11_gram17_right.bind (run row23830Orientation.signs 49 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b690742064a774a676a442539043764274327132869194b064b091b061b0b69064903240742098b34253904386424351405194b064b0b6908253425384b154b1b351b051) = box23830_11_gram19_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b690742064a774a676a442539043764274327132869194b064b091b061b0b69064903240742098b34253904386424351405194b064b0b6908253425384b154b1b351b051 box23830_11_gram19_run0_eq (box23830_11_gram19_run32_eq)

def box23830_11_gram19 : Tree 12 := .close 49 0x764060b764a770b674a6b786867576a486726572764286b1b781654164b0b690742064a774a676a442539043764274327132869194b064b091b061b0b69064903240742098b34253904386424351405194b064b0b6908253425384b154b1b351b051
private theorem box23830_11_gram19_checked : box23830_11_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram19_run (by decide +kernel)

def box23830_11_gram17 : Tree 12 := .split 17 0x904394b071207053904394b08430b7203210738580b14351b251b051405121505310 1 11 (86084061627729) box23830_11_gram18 box23830_11_gram19
private theorem box23830_11_gram17_checked : box23830_11_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram17_run box23830_11_gram17_left_eq box23830_11_gram17_right_eq box23830_11_gram18_checked box23830_11_gram19_checked

def box23830_11_gram13 : Tree 12 := .split 1 0x54b1 0 5 (175995856655868) box23830_11_gram14 box23830_11_gram17
private theorem box23830_11_gram13_checked : box23830_11_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram13_run box23830_11_gram13_left_eq box23830_11_gram13_right_eq box23830_11_gram14_checked box23830_11_gram17_checked

def box23830_11_gram7 : Tree 12 := .split 4 0x7032425132505310 1 11 (80576053334763) box23830_11_gram8 box23830_11_gram13
theorem box23830_11_gram7_checked : box23830_11_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram7_run box23830_11_gram7_left_eq box23830_11_gram7_right_eq box23830_11_gram8_checked box23830_11_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
