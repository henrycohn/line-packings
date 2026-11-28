module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram66_right.bind (run row27773Orientation.signs 3 0x637276423210))).map Grid.toRows)
private def box27773_14_gram84_run0 : Option (Grid 12) := box27773_14_gram84_run0Rows.map Grid.ofRows
private theorem box27773_14_gram84_run0_eq : (box27773_14_gram66_right.bind (run row27773Orientation.signs 3 0x637276423210)) = box27773_14_gram84_run0 := by decide +kernel

private theorem box27773_14_gram84_run : box27773_14_gram66_right.bind (run row27773Orientation.signs 3 0x637276423210) = box27773_14_gram84_run0 :=
  box27773_14_gram84_run0_eq

private def box27773_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram84_run0 0 0 0 5 (143099958150569) false).map Grid.toRows)
private def box27773_14_gram84_left : Option (Grid 12) := box27773_14_gram84_leftRows.map Grid.ofRows
private theorem box27773_14_gram84_left_eq : splitChild? row27773Orientation.signs box27773_14_gram84_run0 0 0 0 5 (143099958150569) false = box27773_14_gram84_left := by decide +kernel

private def box27773_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram84_run0 0 0 0 5 (143099958150569) true).map Grid.toRows)
private def box27773_14_gram84_right : Option (Grid 12) := box27773_14_gram84_rightRows.map Grid.ofRows
private theorem box27773_14_gram84_right_eq : splitChild? row27773Orientation.signs box27773_14_gram84_run0 0 0 0 5 (143099958150569) true = box27773_14_gram84_right := by decide +kernel

private def box27773_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram84_left.bind (run row27773Orientation.signs 4 0xa295923191505210))).map Grid.toRows)
private def box27773_14_gram85_run0 : Option (Grid 12) := box27773_14_gram85_run0Rows.map Grid.ofRows
private theorem box27773_14_gram85_run0_eq : (box27773_14_gram84_left.bind (run row27773Orientation.signs 4 0xa295923191505210)) = box27773_14_gram85_run0 := by decide +kernel

private theorem box27773_14_gram85_run : box27773_14_gram84_left.bind (run row27773Orientation.signs 4 0xa295923191505210) = box27773_14_gram85_run0 :=
  box27773_14_gram85_run0_eq

private def box27773_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram85_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box27773_14_gram85_left : Option (Grid 12) := box27773_14_gram85_leftRows.map Grid.ofRows
private theorem box27773_14_gram85_left_eq : splitChild? row27773Orientation.signs box27773_14_gram85_run0 0 0 1 2 (76520715190640) false = box27773_14_gram85_left := by decide +kernel

private def box27773_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram85_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box27773_14_gram85_right : Option (Grid 12) := box27773_14_gram85_rightRows.map Grid.ofRows
private theorem box27773_14_gram85_right_eq : splitChild? row27773Orientation.signs box27773_14_gram85_run0 0 0 1 2 (76520715190640) true = box27773_14_gram85_right := by decide +kernel

private def box27773_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram85_left.bind (run row27773Orientation.signs 2 0xa2818271))).map Grid.toRows)
private def box27773_14_gram86_run0 : Option (Grid 12) := box27773_14_gram86_run0Rows.map Grid.ofRows
private theorem box27773_14_gram86_run0_eq : (box27773_14_gram85_left.bind (run row27773Orientation.signs 2 0xa2818271)) = box27773_14_gram86_run0 := by decide +kernel

private theorem box27773_14_gram86_run : box27773_14_gram85_left.bind (run row27773Orientation.signs 2 0xa2818271) = box27773_14_gram86_run0 :=
  box27773_14_gram86_run0_eq

private def box27773_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram86_run0 0 0 0 5 (132061714218579) false).map Grid.toRows)
private def box27773_14_gram86_left : Option (Grid 12) := box27773_14_gram86_leftRows.map Grid.ofRows
private theorem box27773_14_gram86_left_eq : splitChild? row27773Orientation.signs box27773_14_gram86_run0 0 0 0 5 (132061714218579) false = box27773_14_gram86_left := by decide +kernel

private def box27773_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram86_run0 0 0 0 5 (132061714218579) true).map Grid.toRows)
private def box27773_14_gram86_right : Option (Grid 12) := box27773_14_gram86_rightRows.map Grid.ofRows
private theorem box27773_14_gram86_right_eq : splitChild? row27773Orientation.signs box27773_14_gram86_run0 0 0 0 5 (132061714218579) true = box27773_14_gram86_right := by decide +kernel

private def box27773_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram86_left.bind (run row27773Orientation.signs 11 0x90539540a26590534350954090536152405153105210))).map Grid.toRows)
private def box27773_14_gram87_run0 : Option (Grid 12) := box27773_14_gram87_run0Rows.map Grid.ofRows
private theorem box27773_14_gram87_run0_eq : (box27773_14_gram86_left.bind (run row27773Orientation.signs 11 0x90539540a26590534350954090536152405153105210)) = box27773_14_gram87_run0 := by decide +kernel

private theorem box27773_14_gram87_run : box27773_14_gram86_left.bind (run row27773Orientation.signs 11 0x90539540a26590534350954090536152405153105210) = box27773_14_gram87_run0 :=
  box27773_14_gram87_run0_eq

private def box27773_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram87_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27773_14_gram87_left : Option (Grid 12) := box27773_14_gram87_leftRows.map Grid.ofRows
private theorem box27773_14_gram87_left_eq : splitChild? row27773Orientation.signs box27773_14_gram87_run0 0 0 1 2 (68563656368651) false = box27773_14_gram87_left := by decide +kernel

private def box27773_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram87_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27773_14_gram87_right : Option (Grid 12) := box27773_14_gram87_rightRows.map Grid.ofRows
private theorem box27773_14_gram87_right_eq : splitChild? row27773Orientation.signs box27773_14_gram87_run0 0 0 1 2 (68563656368651) true = box27773_14_gram87_right := by decide +kernel

private def box27773_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram87_left.bind (run row27773Orientation.signs 25 0x51747154754375327132732173a8a321a283a152a2818271a7217154753273a8a721a321a26571547532a621732152103210))).map Grid.toRows)
private def box27773_14_gram88_run0 : Option (Grid 12) := box27773_14_gram88_run0Rows.map Grid.ofRows
private theorem box27773_14_gram88_run0_eq : (box27773_14_gram87_left.bind (run row27773Orientation.signs 25 0x51747154754375327132732173a8a321a283a152a2818271a7217154753273a8a721a321a26571547532a621732152103210)) = box27773_14_gram88_run0 := by decide +kernel

private theorem box27773_14_gram88_run : box27773_14_gram87_left.bind (run row27773Orientation.signs 25 0x51747154754375327132732173a8a321a283a152a2818271a7217154753273a8a721a321a26571547532a621732152103210) = box27773_14_gram88_run0 :=
  box27773_14_gram88_run0_eq

def box27773_14_gram88 : Tree 12 := .close 25 0x51747154754375327132732173a8a321a283a152a2818271a7217154753273a8a721a321a26571547532a621732152103210
private theorem box27773_14_gram88_checked : box27773_14_gram88.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram88_run (by decide +kernel)

private def box27773_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram87_right.bind (run row27773Orientation.signs 32 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b952b6b265b06596b4b054b593b243b342b490b065b064b593b243b342b490b296b064b062b4a09650a45064509640a065b264b064925360524251a62152103210))).map Grid.toRows)
private def box27773_14_gram89_run0 : Option (Grid 12) := box27773_14_gram89_run0Rows.map Grid.ofRows
private theorem box27773_14_gram89_run0_eq : (box27773_14_gram87_right.bind (run row27773Orientation.signs 32 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b952b6b265b06596b4b054b593b243b342b490b065b064b593b243b342b490b296b064b062b4a09650a45064509640a065b264b064925360524251a62152103210)) = box27773_14_gram89_run0 := by decide +kernel

private def box27773_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram89_run0.bind (run row27773Orientation.signs 16 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b9))).map Grid.toRows)
private def box27773_14_gram89_run32 : Option (Grid 12) := box27773_14_gram89_run32Rows.map Grid.ofRows
private theorem box27773_14_gram89_run32_eq : (box27773_14_gram89_run0.bind (run row27773Orientation.signs 16 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b9)) = box27773_14_gram89_run32 := by decide +kernel

private theorem box27773_14_gram89_run : box27773_14_gram87_right.bind (run row27773Orientation.signs 48 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b952b6b265b06596b4b054b593b243b342b490b065b064b593b243b342b490b296b064b062b4a09650a45064509640a065b264b064925360524251a62152103210) = box27773_14_gram89_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b952b6b265b06596b4b054b593b243b342b490b065b064b593b243b342b490b296b064b062b4a09650a45064509640a065b264b064925360524251a62152103210 box27773_14_gram89_run0_eq (box27773_14_gram89_run32_eq)

def box27773_14_gram89 : Tree 12 := .close 48 0xb2636352b342532163b952b6b26596b4b5935263b243b562b3424251b49063b952b6b265b06596b4b054b593b243b342b490b065b064b593b243b342b490b296b064b062b4a09650a45064509640a065b264b064925360524251a62152103210
private theorem box27773_14_gram89_checked : box27773_14_gram89.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram89_run (by decide +kernel)

def box27773_14_gram87 : Tree 12 := .split 11 0x90539540a26590534350954090536152405153105210 1 2 (68563656368651) box27773_14_gram88 box27773_14_gram89
private theorem box27773_14_gram87_checked : box27773_14_gram87.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram87_run box27773_14_gram87_left_eq box27773_14_gram87_right_eq box27773_14_gram88_checked box27773_14_gram89_checked

private def box27773_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram86_right.bind (run row27773Orientation.signs 32 0xb4a0b264b06490534231b4a04390a4509540a495b064a0839053a32195409053803282a19540a265a0659053a62160219540a265905361526052405153105210))).map Grid.toRows)
private def box27773_14_gram90_run0 : Option (Grid 12) := box27773_14_gram90_run0Rows.map Grid.ofRows
private theorem box27773_14_gram90_run0_eq : (box27773_14_gram86_right.bind (run row27773Orientation.signs 32 0xb4a0b264b06490534231b4a04390a4509540a495b064a0839053a32195409053803282a19540a265a0659053a62160219540a265905361526052405153105210)) = box27773_14_gram90_run0 := by decide +kernel

private theorem box27773_14_gram90_run : box27773_14_gram86_right.bind (run row27773Orientation.signs 32 0xb4a0b264b06490534231b4a04390a4509540a495b064a0839053a32195409053803282a19540a265a0659053a62160219540a265905361526052405153105210) = box27773_14_gram90_run0 :=
  box27773_14_gram90_run0_eq

private def box27773_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram90_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27773_14_gram90_left : Option (Grid 12) := box27773_14_gram90_leftRows.map Grid.ofRows
private theorem box27773_14_gram90_left_eq : splitChild? row27773Orientation.signs box27773_14_gram90_run0 0 0 1 2 (68563656368651) false = box27773_14_gram90_left := by decide +kernel

private def box27773_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram90_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27773_14_gram90_right : Option (Grid 12) := box27773_14_gram90_rightRows.map Grid.ofRows
private theorem box27773_14_gram90_right_eq : splitChild? row27773Orientation.signs box27773_14_gram90_run0 0 0 1 2 (68563656368651) true = box27773_14_gram90_right := by decide +kernel

private def box27773_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram90_left.bind (run row27773Orientation.signs 32 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593b093b243b043b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a4214321b49096509640a265b264b0649253b06261526052425152103210))).map Grid.toRows)
private def box27773_14_gram91_run0 : Option (Grid 12) := box27773_14_gram91_run0Rows.map Grid.ofRows
private theorem box27773_14_gram91_run0_eq : (box27773_14_gram90_left.bind (run row27773Orientation.signs 32 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593b093b243b043b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a4214321b49096509640a265b264b0649253b06261526052425152103210)) = box27773_14_gram91_run0 := by decide +kernel

private def box27773_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram91_run0.bind (run row27773Orientation.signs 16 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593))).map Grid.toRows)
private def box27773_14_gram91_run32 : Option (Grid 12) := box27773_14_gram91_run32Rows.map Grid.ofRows
private theorem box27773_14_gram91_run32_eq : (box27773_14_gram91_run0.bind (run row27773Orientation.signs 16 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593)) = box27773_14_gram91_run32 := by decide +kernel

private theorem box27773_14_gram91_run : box27773_14_gram90_left.bind (run row27773Orientation.signs 48 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593b093b243b043b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a4214321b49096509640a265b264b0649253b06261526052425152103210) = box27773_14_gram91_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593b093b243b043b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a4214321b49096509640a265b264b0649253b06261526052425152103210 box27773_14_gram91_run0_eq (box27773_14_gram91_run32_eq)

def box27773_14_gram91 : Tree 12 := .close 48 0x326563b4b364b46364536352b34242515321b49063b952b6b265b06596b4b593b093b243b043b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a4214321b49096509640a265b264b0649253b06261526052425152103210
private theorem box27773_14_gram91_checked : box27773_14_gram91.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram91_run (by decide +kernel)

private def box27773_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram90_right.bind (run row27773Orientation.signs 32 0xb265b593b2635263b243b562b342b49063b9b265b065b054b593b243b342b49096509640b296b06263214321602196509640b264b064925361526052425152103210))).map Grid.toRows)
private def box27773_14_gram92_run0 : Option (Grid 12) := box27773_14_gram92_run0Rows.map Grid.ofRows
private theorem box27773_14_gram92_run0_eq : (box27773_14_gram90_right.bind (run row27773Orientation.signs 32 0xb265b593b2635263b243b562b342b49063b9b265b065b054b593b243b342b49096509640b296b06263214321602196509640b264b064925361526052425152103210)) = box27773_14_gram92_run0 := by decide +kernel

private def box27773_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram92_run0.bind (run row27773Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27773_14_gram92_run32 : Option (Grid 12) := box27773_14_gram92_run32Rows.map Grid.ofRows
private theorem box27773_14_gram92_run32_eq : (box27773_14_gram92_run0.bind (run row27773Orientation.signs 1 0xb265)) = box27773_14_gram92_run32 := by decide +kernel

private theorem box27773_14_gram92_run : box27773_14_gram90_right.bind (run row27773Orientation.signs 33 0xb265b593b2635263b243b562b342b49063b9b265b065b054b593b243b342b49096509640b296b06263214321602196509640b264b064925361526052425152103210) = box27773_14_gram92_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0xb265b593b2635263b243b562b342b49063b9b265b065b054b593b243b342b49096509640b296b06263214321602196509640b264b064925361526052425152103210 box27773_14_gram92_run0_eq (box27773_14_gram92_run32_eq)

def box27773_14_gram92 : Tree 12 := .close 33 0xb265b593b2635263b243b562b342b49063b9b265b065b054b593b243b342b49096509640b296b06263214321602196509640b264b064925361526052425152103210
private theorem box27773_14_gram92_checked : box27773_14_gram92.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram92_run (by decide +kernel)

def box27773_14_gram90 : Tree 12 := .split 32 0xb4a0b264b06490534231b4a04390a4509540a495b064a0839053a32195409053803282a19540a265a0659053a62160219540a265905361526052405153105210 1 2 (68563656368651) box27773_14_gram91 box27773_14_gram92
private theorem box27773_14_gram90_checked : box27773_14_gram90.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram90_run box27773_14_gram90_left_eq box27773_14_gram90_right_eq box27773_14_gram91_checked box27773_14_gram92_checked

def box27773_14_gram86 : Tree 12 := .split 2 0xa2818271 0 5 (132061714218579) box27773_14_gram87 box27773_14_gram90
private theorem box27773_14_gram86_checked : box27773_14_gram86.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram86_run box27773_14_gram86_left_eq box27773_14_gram86_right_eq box27773_14_gram87_checked box27773_14_gram90_checked

private def box27773_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram85_right.bind (run row27773Orientation.signs 8 0xa2656152a28182718231732152103210))).map Grid.toRows)
private def box27773_14_gram93_run0 : Option (Grid 12) := box27773_14_gram93_run0Rows.map Grid.ofRows
private theorem box27773_14_gram93_run0_eq : (box27773_14_gram85_right.bind (run row27773Orientation.signs 8 0xa2656152a28182718231732152103210)) = box27773_14_gram93_run0 := by decide +kernel

private theorem box27773_14_gram93_run : box27773_14_gram85_right.bind (run row27773Orientation.signs 8 0xa2656152a28182718231732152103210) = box27773_14_gram93_run0 :=
  box27773_14_gram93_run0_eq

private def box27773_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram93_run0 0 0 0 5 (132061714218579) false).map Grid.toRows)
private def box27773_14_gram93_left : Option (Grid 12) := box27773_14_gram93_leftRows.map Grid.ofRows
private theorem box27773_14_gram93_left_eq : splitChild? row27773Orientation.signs box27773_14_gram93_run0 0 0 0 5 (132061714218579) false = box27773_14_gram93_left := by decide +kernel

private def box27773_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram93_run0 0 0 0 5 (132061714218579) true).map Grid.toRows)
private def box27773_14_gram93_right : Option (Grid 12) := box27773_14_gram93_rightRows.map Grid.ofRows
private theorem box27773_14_gram93_right_eq : splitChild? row27773Orientation.signs box27773_14_gram93_run0 0 0 0 5 (132061714218579) true = box27773_14_gram93_right := by decide +kernel

private def box27773_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram93_left.bind (run row27773Orientation.signs 12 0x9053954090539540a265905361524051a621435053105210))).map Grid.toRows)
private def box27773_14_gram94_run0 : Option (Grid 12) := box27773_14_gram94_run0Rows.map Grid.ofRows
private theorem box27773_14_gram94_run0_eq : (box27773_14_gram93_left.bind (run row27773Orientation.signs 12 0x9053954090539540a265905361524051a621435053105210)) = box27773_14_gram94_run0 := by decide +kernel

private theorem box27773_14_gram94_run : box27773_14_gram93_left.bind (run row27773Orientation.signs 12 0x9053954090539540a265905361524051a621435053105210) = box27773_14_gram94_run0 :=
  box27773_14_gram94_run0_eq

private def box27773_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram94_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27773_14_gram94_left : Option (Grid 12) := box27773_14_gram94_leftRows.map Grid.ofRows
private theorem box27773_14_gram94_left_eq : splitChild? row27773Orientation.signs box27773_14_gram94_run0 0 0 1 2 (84477774012628) false = box27773_14_gram94_left := by decide +kernel

private def box27773_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram94_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27773_14_gram94_right : Option (Grid 12) := box27773_14_gram94_rightRows.map Grid.ofRows
private theorem box27773_14_gram94_right_eq : splitChild? row27773Orientation.signs box27773_14_gram94_run0 0 0 1 2 (84477774012628) true = box27773_14_gram94_right := by decide +kernel

private def box27773_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram94_left.bind (run row27773Orientation.signs 29 0x52b6b593b243b342b490b065b593b342b032b490b296b0624321b4a09650a4509640a065b264a083925360526042b03280324251a32152103210))).map Grid.toRows)
private def box27773_14_gram95_run0 : Option (Grid 12) := box27773_14_gram95_run0Rows.map Grid.ofRows
private theorem box27773_14_gram95_run0_eq : (box27773_14_gram94_left.bind (run row27773Orientation.signs 29 0x52b6b593b243b342b490b065b593b342b032b490b296b0624321b4a09650a4509640a065b264a083925360526042b03280324251a32152103210)) = box27773_14_gram95_run0 := by decide +kernel

private theorem box27773_14_gram95_run : box27773_14_gram94_left.bind (run row27773Orientation.signs 29 0x52b6b593b243b342b490b065b593b342b032b490b296b0624321b4a09650a4509640a065b264a083925360526042b03280324251a32152103210) = box27773_14_gram95_run0 :=
  box27773_14_gram95_run0_eq

def box27773_14_gram95 : Tree 12 := .close 29 0x52b6b593b243b342b490b065b593b342b032b490b296b0624321b4a09650a4509640a065b264a083925360526042b03280324251a32152103210
private theorem box27773_14_gram95_checked : box27773_14_gram95.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram95_run (by decide +kernel)

private def box27773_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram94_right.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321b4a09650a4509640b176b7a5a265a065b7949754b593a0839253b162615260526042a732763275327132b0328032a28142518231a621a3217321632152103210))).map Grid.toRows)
private def box27773_14_gram96_run0 : Option (Grid 12) := box27773_14_gram96_run0Rows.map Grid.ofRows
private theorem box27773_14_gram96_run0_eq : (box27773_14_gram94_right.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321b4a09650a4509640b176b7a5a265a065b7949754b593a0839253b162615260526042a732763275327132b0328032a28142518231a621a3217321632152103210)) = box27773_14_gram96_run0 := by decide +kernel

private def box27773_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram96_run0.bind (run row27773Orientation.signs 26 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321))).map Grid.toRows)
private def box27773_14_gram96_run32 : Option (Grid 12) := box27773_14_gram96_run32Rows.map Grid.ofRows
private theorem box27773_14_gram96_run32_eq : (box27773_14_gram96_run0.bind (run row27773Orientation.signs 26 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321)) = box27773_14_gram96_run32 := by decide +kernel

private theorem box27773_14_gram96_run : box27773_14_gram94_right.bind (run row27773Orientation.signs 58 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321b4a09650a4509640b176b7a5a265a065b7949754b593a0839253b162615260526042a732763275327132b0328032a28142518231a621a3217321632152103210) = box27773_14_gram96_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321b4a09650a4509640b176b7a5a265a065b7949754b593a0839253b162615260526042a732763275327132b0328032a28142518231a621a3217321632152103210 box27773_14_gram96_run0_eq (box27773_14_gram96_run32_eq)

def box27773_14_gram96 : Tree 12 := .close 58 0x50b6b576b7a5b065b5936053b043b3627632b032b49063b9b5a6b296b376b7a5b593b243b342a732b0a1a6217621a32163214321b4a09650a4509640b176b7a5a265a065b7949754b593a0839253b162615260526042a732763275327132b0328032a28142518231a621a3217321632152103210
private theorem box27773_14_gram96_checked : box27773_14_gram96.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram96_run (by decide +kernel)

def box27773_14_gram94 : Tree 12 := .split 12 0x9053954090539540a265905361524051a621435053105210 1 2 (84477774012628) box27773_14_gram95 box27773_14_gram96
private theorem box27773_14_gram94_checked : box27773_14_gram94.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram94_run box27773_14_gram94_left_eq box27773_14_gram94_right_eq box27773_14_gram95_checked box27773_14_gram96_checked

private def box27773_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram93_right.bind (run row27773Orientation.signs 30 0x4390954075947194a05497539053b0729540b7a5a495a0659053a42143509540a265b794709497549753905361526052753242514051a62153105210))).map Grid.toRows)
private def box27773_14_gram97_run0 : Option (Grid 12) := box27773_14_gram97_run0Rows.map Grid.ofRows
private theorem box27773_14_gram97_run0_eq : (box27773_14_gram93_right.bind (run row27773Orientation.signs 30 0x4390954075947194a05497539053b0729540b7a5a495a0659053a42143509540a265b794709497549753905361526052753242514051a62153105210)) = box27773_14_gram97_run0 := by decide +kernel

private theorem box27773_14_gram97_run : box27773_14_gram93_right.bind (run row27773Orientation.signs 30 0x4390954075947194a05497539053b0729540b7a5a495a0659053a42143509540a265b794709497549753905361526052753242514051a62153105210) = box27773_14_gram97_run0 :=
  box27773_14_gram97_run0_eq

private def box27773_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram97_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27773_14_gram97_left : Option (Grid 12) := box27773_14_gram97_leftRows.map Grid.ofRows
private theorem box27773_14_gram97_left_eq : splitChild? row27773Orientation.signs box27773_14_gram97_run0 0 0 1 2 (84477774012628) false = box27773_14_gram97_left := by decide +kernel

private def box27773_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram97_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27773_14_gram97_right : Option (Grid 12) := box27773_14_gram97_rightRows.map Grid.ofRows
private theorem box27773_14_gram97_right_eq : splitChild? row27773Orientation.signs box27773_14_gram97_run0 0 0 1 2 (84477774012628) true = box27773_14_gram97_right := by decide +kernel

private def box27773_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram97_left.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296b376b7a5b243b342a721762163214321b4a0964064a5a265a0657194b593a08397539253615260527532b032803242519231a621a421a3217321602152103210))).map Grid.toRows)
private def box27773_14_gram98_run0 : Option (Grid 12) := box27773_14_gram98_run0Rows.map Grid.ofRows
private theorem box27773_14_gram98_run0_eq : (box27773_14_gram97_left.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296b376b7a5b243b342a721762163214321b4a0964064a5a265a0657194b593a08397539253615260527532b032803242519231a621a421a3217321602152103210)) = box27773_14_gram98_run0 := by decide +kernel

private def box27773_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram98_run0.bind (run row27773Orientation.signs 16 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296))).map Grid.toRows)
private def box27773_14_gram98_run32 : Option (Grid 12) := box27773_14_gram98_run32Rows.map Grid.ofRows
private theorem box27773_14_gram98_run32_eq : (box27773_14_gram98_run0.bind (run row27773Orientation.signs 16 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296)) = box27773_14_gram98_run32 := by decide +kernel

private theorem box27773_14_gram98_run : box27773_14_gram97_left.bind (run row27773Orientation.signs 48 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296b376b7a5b243b342a721762163214321b4a0964064a5a265a0657194b593a08397539253615260527532b032803242519231a621a421a3217321602152103210) = box27773_14_gram98_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296b376b7a5b243b342a721762163214321b4a0964064a5a265a0657194b593a08397539253615260527532b032803242519231a621a421a3217321602152103210 box27773_14_gram98_run0_eq (box27773_14_gram98_run32_eq)

def box27773_14_gram98 : Tree 12 := .close 48 0x50b6b576b7a5b0657594b593b0936053b043b492b562b3627632b03263b9b296b376b7a5b243b342a721762163214321b4a0964064a5a265a0657194b593a08397539253615260527532b032803242519231a621a421a3217321602152103210
private theorem box27773_14_gram98_checked : box27773_14_gram98.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram98_run (by decide +kernel)

private def box27773_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram97_right.bind (run row27773Orientation.signs 32 0x52b6b593b2939253b2434321b4a0a098b376b7a5a9759875a475a065b79475949754b59397536352b3426042a73285327532b032803282a1a28142518231a6217621a32173216321b4a052103210))).map Grid.toRows)
private def box27773_14_gram99_run0 : Option (Grid 12) := box27773_14_gram99_run0Rows.map Grid.ofRows
private theorem box27773_14_gram99_run0_eq : (box27773_14_gram97_right.bind (run row27773Orientation.signs 32 0x52b6b593b2939253b2434321b4a0a098b376b7a5a9759875a475a065b79475949754b59397536352b3426042a73285327532b032803282a1a28142518231a6217621a32173216321b4a052103210)) = box27773_14_gram99_run0 := by decide +kernel

private def box27773_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram99_run0.bind (run row27773Orientation.signs 7 0x52b6b593b2939253b2434321b4a0))).map Grid.toRows)
private def box27773_14_gram99_run32 : Option (Grid 12) := box27773_14_gram99_run32Rows.map Grid.ofRows
private theorem box27773_14_gram99_run32_eq : (box27773_14_gram99_run0.bind (run row27773Orientation.signs 7 0x52b6b593b2939253b2434321b4a0)) = box27773_14_gram99_run32 := by decide +kernel

private theorem box27773_14_gram99_run : box27773_14_gram97_right.bind (run row27773Orientation.signs 39 0x52b6b593b2939253b2434321b4a0a098b376b7a5a9759875a475a065b79475949754b59397536352b3426042a73285327532b032803282a1a28142518231a6217621a32173216321b4a052103210) = box27773_14_gram99_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0x52b6b593b2939253b2434321b4a0a098b376b7a5a9759875a475a065b79475949754b59397536352b3426042a73285327532b032803282a1a28142518231a6217621a32173216321b4a052103210 box27773_14_gram99_run0_eq (box27773_14_gram99_run32_eq)

def box27773_14_gram99 : Tree 12 := .close 39 0x52b6b593b2939253b2434321b4a0a098b376b7a5a9759875a475a065b79475949754b59397536352b3426042a73285327532b032803282a1a28142518231a6217621a32173216321b4a052103210
private theorem box27773_14_gram99_checked : box27773_14_gram99.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram99_run (by decide +kernel)

def box27773_14_gram97 : Tree 12 := .split 30 0x4390954075947194a05497539053b0729540b7a5a495a0659053a42143509540a265b794709497549753905361526052753242514051a62153105210 1 2 (84477774012628) box27773_14_gram98 box27773_14_gram99
private theorem box27773_14_gram97_checked : box27773_14_gram97.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram97_run box27773_14_gram97_left_eq box27773_14_gram97_right_eq box27773_14_gram98_checked box27773_14_gram99_checked

def box27773_14_gram93 : Tree 12 := .split 8 0xa2656152a28182718231732152103210 0 5 (132061714218579) box27773_14_gram94 box27773_14_gram97
private theorem box27773_14_gram93_checked : box27773_14_gram93.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram93_run box27773_14_gram93_left_eq box27773_14_gram93_right_eq box27773_14_gram94_checked box27773_14_gram97_checked

def box27773_14_gram85 : Tree 12 := .split 4 0xa295923191505210 1 2 (76520715190640) box27773_14_gram86 box27773_14_gram93
private theorem box27773_14_gram85_checked : box27773_14_gram85.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram85_run box27773_14_gram85_left_eq box27773_14_gram85_right_eq box27773_14_gram86_checked box27773_14_gram93_checked

private def box27773_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram84_right.bind (run row27773Orientation.signs 32 0x5431539043909540905350439051405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043109043504353414031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_14_gram100_run0 : Option (Grid 12) := box27773_14_gram100_run0Rows.map Grid.ofRows
private theorem box27773_14_gram100_run0_eq : (box27773_14_gram84_right.bind (run row27773Orientation.signs 32 0x5431539043909540905350439051405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043109043504353414031439090434390431090534051435095405310)) = box27773_14_gram100_run0 := by decide +kernel

private def box27773_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram100_run0.bind (run row27773Orientation.signs 26 0x54315390439095409053504390514051534140314390954053104310509490535341403143909540531043105094905353414031))).map Grid.toRows)
private def box27773_14_gram100_run32 : Option (Grid 12) := box27773_14_gram100_run32Rows.map Grid.ofRows
private theorem box27773_14_gram100_run32_eq : (box27773_14_gram100_run0.bind (run row27773Orientation.signs 26 0x54315390439095409053504390514051534140314390954053104310509490535341403143909540531043105094905353414031)) = box27773_14_gram100_run32 := by decide +kernel

private theorem box27773_14_gram100_run : box27773_14_gram84_right.bind (run row27773Orientation.signs 58 0x5431539043909540905350439051405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043109043504353414031439090434390431090534051435095405310) = box27773_14_gram100_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0x5431539043909540905350439051405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043109043504353414031439090434390431090534051435095405310 box27773_14_gram100_run0_eq (box27773_14_gram100_run32_eq)

def box27773_14_gram100 : Tree 12 := .close 58 0x5431539043909540905350439051405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043109043504353414031439090434390431090534051435095405310
private theorem box27773_14_gram100_checked : box27773_14_gram100.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram100_run (by decide +kernel)

def box27773_14_gram84 : Tree 12 := .split 3 0x637276423210 0 5 (143099958150569) box27773_14_gram85 box27773_14_gram100
theorem box27773_14_gram84_checked : box27773_14_gram84.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram84_run box27773_14_gram84_left_eq box27773_14_gram84_right_eq box27773_14_gram85_checked box27773_14_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
