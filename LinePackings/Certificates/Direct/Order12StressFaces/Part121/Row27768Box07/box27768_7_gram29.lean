module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds

/-! # Gram checks for row 27768 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram1_right.bind (run row27768Orientation.signs 13 0x2130321050212130321021303210213032102130321021303210))).map Grid.toRows)
private def box27768_7_gram29_run0 : Option (Grid 12) := box27768_7_gram29_run0Rows.map Grid.ofRows
private theorem box27768_7_gram29_run0_eq : (box27768_7_gram1_right.bind (run row27768Orientation.signs 13 0x2130321050212130321021303210213032102130321021303210)) = box27768_7_gram29_run0 := by decide +kernel

private theorem box27768_7_gram29_run : box27768_7_gram1_right.bind (run row27768Orientation.signs 13 0x2130321050212130321021303210213032102130321021303210) = box27768_7_gram29_run0 :=
  box27768_7_gram29_run0_eq

private def box27768_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram29_run0 0 0 0 5 (71738157913549) false).map Grid.toRows)
private def box27768_7_gram29_left : Option (Grid 12) := box27768_7_gram29_leftRows.map Grid.ofRows
private theorem box27768_7_gram29_left_eq : splitChild? row27768Orientation.signs box27768_7_gram29_run0 0 0 0 5 (71738157913549) false = box27768_7_gram29_left := by decide +kernel

private def box27768_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram29_run0 0 0 0 5 (71738157913549) true).map Grid.toRows)
private def box27768_7_gram29_right : Option (Grid 12) := box27768_7_gram29_rightRows.map Grid.ofRows
private theorem box27768_7_gram29_right_eq : splitChild? row27768Orientation.signs box27768_7_gram29_run0 0 0 0 5 (71738157913549) true = box27768_7_gram29_right := by decide +kernel

private def box27768_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram29_left.bind (run row27768Orientation.signs 32 0x8032a2717321964071548593b0838273a9536372607298327532a321732170217154925390537532803287a173219540a287b264715482739053753242314031732143509540732070549053403143506042435142517521532195405210))).map Grid.toRows)
private def box27768_7_gram30_run0 : Option (Grid 12) := box27768_7_gram30_run0Rows.map Grid.ofRows
private theorem box27768_7_gram30_run0_eq : (box27768_7_gram29_left.bind (run row27768Orientation.signs 32 0x8032a2717321964071548593b0838273a9536372607298327532a321732170217154925390537532803287a173219540a287b264715482739053753242314031732143509540732070549053403143506042435142517521532195405210)) = box27768_7_gram30_run0 := by decide +kernel

private def box27768_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram30_run0.bind (run row27768Orientation.signs 15 0x8032a2717321964071548593b0838273a9536372607298327532a3217321))).map Grid.toRows)
private def box27768_7_gram30_run32 : Option (Grid 12) := box27768_7_gram30_run32Rows.map Grid.ofRows
private theorem box27768_7_gram30_run32_eq : (box27768_7_gram30_run0.bind (run row27768Orientation.signs 15 0x8032a2717321964071548593b0838273a9536372607298327532a3217321)) = box27768_7_gram30_run32 := by decide +kernel

private theorem box27768_7_gram30_run : box27768_7_gram29_left.bind (run row27768Orientation.signs 47 0x8032a2717321964071548593b0838273a9536372607298327532a321732170217154925390537532803287a173219540a287b264715482739053753242314031732143509540732070549053403143506042435142517521532195405210) = box27768_7_gram30_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x8032a2717321964071548593b0838273a9536372607298327532a321732170217154925390537532803287a173219540a287b264715482739053753242314031732143509540732070549053403143506042435142517521532195405210 box27768_7_gram30_run0_eq (box27768_7_gram30_run32_eq)

private def box27768_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram30_run32 0 0 0 5 (49537340430827) false).map Grid.toRows)
private def box27768_7_gram30_left : Option (Grid 12) := box27768_7_gram30_leftRows.map Grid.ofRows
private theorem box27768_7_gram30_left_eq : splitChild? row27768Orientation.signs box27768_7_gram30_run32 0 0 0 5 (49537340430827) false = box27768_7_gram30_left := by decide +kernel

private def box27768_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram30_run32 0 0 0 5 (49537340430827) true).map Grid.toRows)
private def box27768_7_gram30_right : Option (Grid 12) := box27768_7_gram30_rightRows.map Grid.ofRows
private theorem box27768_7_gram30_right_eq : splitChild? row27768Orientation.signs box27768_7_gram30_run32 0 0 0 5 (49537340430827) true = box27768_7_gram30_right := by decide +kernel

private def box27768_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram30_left.bind (run row27768Orientation.signs 32 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b4904350925096409540632086b982b998a5b495a19571548593a983b083925391539053b362b062a9529652a352635260529832753280514051534140318521502143509250915095405210))).map Grid.toRows)
private def box27768_7_gram31_run0 : Option (Grid 12) := box27768_7_gram31_run0Rows.map Grid.ofRows
private theorem box27768_7_gram31_run0_eq : (box27768_7_gram30_left.bind (run row27768Orientation.signs 32 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b4904350925096409540632086b982b998a5b495a19571548593a983b083925391539053b362b062a9529652a352635260529832753280514051534140318521502143509250915095405210)) = box27768_7_gram31_run0 := by decide +kernel

private def box27768_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram31_run0.bind (run row27768Orientation.signs 23 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b49043509250964095406320))).map Grid.toRows)
private def box27768_7_gram31_run32 : Option (Grid 12) := box27768_7_gram31_run32Rows.map Grid.ofRows
private theorem box27768_7_gram31_run32_eq : (box27768_7_gram31_run0.bind (run row27768Orientation.signs 23 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b49043509250964095406320)) = box27768_7_gram31_run32 := by decide +kernel

private theorem box27768_7_gram31_run : box27768_7_gram30_left.bind (run row27768Orientation.signs 55 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b4904350925096409540632086b982b998a5b495a19571548593a983b083925391539053b362b062a9529652a352635260529832753280514051534140318521502143509250915095405210) = box27768_7_gram31_run32 :=
  run_from_eq row27768Orientation.signs 32 23 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b4904350925096409540632086b982b998a5b495a19571548593a983b083925391539053b362b062a9529652a352635260529832753280514051534140318521502143509250915095405210 box27768_7_gram31_run0_eq (box27768_7_gram31_run32_eq)

def box27768_7_gram31 : Tree 12 := .close 55 0x98b698a596b48593a983867385a2a3826372a952a3526352763287a1a27153417321b4904350925096409540632086b982b998a5b495a19571548593a983b083925391539053b362b062a9529652a352635260529832753280514051534140318521502143509250915095405210
private theorem box27768_7_gram31_checked : box27768_7_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram31_run (by decide +kernel)

private theorem box27768_7_gram32_run : box27768_7_gram30_right.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram30_right :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram30_right

private def box27768_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram30_right 0 0 0 5 (60637749172188) false).map Grid.toRows)
private def box27768_7_gram32_left : Option (Grid 12) := box27768_7_gram32_leftRows.map Grid.ofRows
private theorem box27768_7_gram32_left_eq : splitChild? row27768Orientation.signs box27768_7_gram30_right 0 0 0 5 (60637749172188) false = box27768_7_gram32_left := by decide +kernel

private def box27768_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram30_right 0 0 0 5 (60637749172188) true).map Grid.toRows)
private def box27768_7_gram32_right : Option (Grid 12) := box27768_7_gram32_rightRows.map Grid.ofRows
private theorem box27768_7_gram32_right_eq : splitChild? row27768Orientation.signs box27768_7_gram30_right 0 0 0 5 (60637749172188) true = box27768_7_gram32_right := by decide +kernel

private def box27768_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram32_left.bind (run row27768Orientation.signs 32 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b08386738273905363726072b062a952a352763287a1a2717321965095402130b26471547054859381939053b4926352605298327532405142314350925032509150954053105210))).map Grid.toRows)
private def box27768_7_gram33_run0 : Option (Grid 12) := box27768_7_gram33_run0Rows.map Grid.ofRows
private theorem box27768_7_gram33_run0_eq : (box27768_7_gram32_left.bind (run row27768Orientation.signs 32 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b08386738273905363726072b062a952a352763287a1a2717321965095402130b26471547054859381939053b4926352605298327532405142314350925032509150954053105210)) = box27768_7_gram33_run0 := by decide +kernel

private def box27768_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram33_run0.bind (run row27768Orientation.signs 23 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b083867382739053))).map Grid.toRows)
private def box27768_7_gram33_run32 : Option (Grid 12) := box27768_7_gram33_run32Rows.map Grid.ofRows
private theorem box27768_7_gram33_run32_eq : (box27768_7_gram33_run0.bind (run row27768Orientation.signs 23 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b083867382739053)) = box27768_7_gram33_run32 := by decide +kernel

private theorem box27768_7_gram33_run : box27768_7_gram32_left.bind (run row27768Orientation.signs 55 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b08386738273905363726072b062a952a352763287a1a2717321965095402130b26471547054859381939053b4926352605298327532405142314350925032509150954053105210) = box27768_7_gram33_run32 :=
  run_from_eq row27768Orientation.signs 32 23 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b08386738273905363726072b062a952a352763287a1a2717321965095402130b26471547054859381939053b4926352605298327532405142314350925032509150954053105210 box27768_7_gram33_run0_eq (box27768_7_gram33_run32_eq)

def box27768_7_gram33 : Tree 12 := .close 55 0x409898b6847696b484938673983276328032b49096506350925086b982b996b8638798a5a983b08386738273905363726072b062a952a352763287a1a2717321965095402130b26471547054859381939053b4926352605298327532405142314350925032509150954053105210
private theorem box27768_7_gram33_checked : box27768_7_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram33_run (by decide +kernel)

private def box27768_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram32_right.bind (run row27768Orientation.signs 28 0x90b696b460b4b084b0648493b0839053b342843280328271b490965064504350715481938093b06260529832753242514051915053105210))).map Grid.toRows)
private def box27768_7_gram34_run0 : Option (Grid 12) := box27768_7_gram34_run0Rows.map Grid.ofRows
private theorem box27768_7_gram34_run0_eq : (box27768_7_gram32_right.bind (run row27768Orientation.signs 28 0x90b696b460b4b084b0648493b0839053b342843280328271b490965064504350715481938093b06260529832753242514051915053105210)) = box27768_7_gram34_run0 := by decide +kernel

private theorem box27768_7_gram34_run : box27768_7_gram32_right.bind (run row27768Orientation.signs 28 0x90b696b460b4b084b0648493b0839053b342843280328271b490965064504350715481938093b06260529832753242514051915053105210) = box27768_7_gram34_run0 :=
  box27768_7_gram34_run0_eq

def box27768_7_gram34 : Tree 12 := .close 28 0x90b696b460b4b084b0648493b0839053b342843280328271b490965064504350715481938093b06260529832753242514051915053105210
private theorem box27768_7_gram34_checked : box27768_7_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram34_run (by decide +kernel)

def box27768_7_gram32 : Tree 12 := .split 0 0x0 0 5 (60637749172188) box27768_7_gram33 box27768_7_gram34
private theorem box27768_7_gram32_checked : box27768_7_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram32_run box27768_7_gram32_left_eq box27768_7_gram32_right_eq box27768_7_gram33_checked box27768_7_gram34_checked

def box27768_7_gram30 : Tree 12 := .split 47 0x8032a2717321964071548593b0838273a9536372607298327532a321732170217154925390537532803287a173219540a287b264715482739053753242314031732143509540732070549053403143506042435142517521532195405210 0 5 (49537340430827) box27768_7_gram31 box27768_7_gram32
private theorem box27768_7_gram30_checked : box27768_7_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram30_run box27768_7_gram30_left_eq box27768_7_gram30_right_eq box27768_7_gram31_checked box27768_7_gram32_checked

private def box27768_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram29_right.bind (run row27768Orientation.signs 9 0x6320732173a1a321a271a251425140515210))).map Grid.toRows)
private def box27768_7_gram35_run0 : Option (Grid 12) := box27768_7_gram35_run0Rows.map Grid.ofRows
private theorem box27768_7_gram35_run0_eq : (box27768_7_gram29_right.bind (run row27768Orientation.signs 9 0x6320732173a1a321a271a251425140515210)) = box27768_7_gram35_run0 := by decide +kernel

private theorem box27768_7_gram35_run : box27768_7_gram29_right.bind (run row27768Orientation.signs 9 0x6320732173a1a321a271a251425140515210) = box27768_7_gram35_run0 :=
  box27768_7_gram35_run0_eq

private def box27768_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram35_run0 0 0 0 5 (93938975396271) false).map Grid.toRows)
private def box27768_7_gram35_left : Option (Grid 12) := box27768_7_gram35_leftRows.map Grid.ofRows
private theorem box27768_7_gram35_left_eq : splitChild? row27768Orientation.signs box27768_7_gram35_run0 0 0 0 5 (93938975396271) false = box27768_7_gram35_left := by decide +kernel

private def box27768_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram35_run0 0 0 0 5 (93938975396271) true).map Grid.toRows)
private def box27768_7_gram35_right : Option (Grid 12) := box27768_7_gram35_rightRows.map Grid.ofRows
private theorem box27768_7_gram35_right_eq : splitChild? row27768Orientation.signs box27768_7_gram35_run0 0 0 0 5 (93938975396271) true = box27768_7_gram35_right := by decide +kernel

private def box27768_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram35_left.bind (run row27768Orientation.signs 32 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1a2718271862173219650964095407154827392539053753287a18271732143509540715490536352615260526342604275324051423153214350954053105210))).map Grid.toRows)
private def box27768_7_gram36_run0 : Option (Grid 12) := box27768_7_gram36_run0Rows.map Grid.ofRows
private theorem box27768_7_gram36_run0_eq : (box27768_7_gram35_left.bind (run row27768Orientation.signs 32 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1a2718271862173219650964095407154827392539053753287a18271732143509540715490536352615260526342604275324051423153214350954053105210)) = box27768_7_gram36_run0 := by decide +kernel

private def box27768_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram36_run0.bind (run row27768Orientation.signs 32 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1))).map Grid.toRows)
private def box27768_7_gram36_run32 : Option (Grid 12) := box27768_7_gram36_run32Rows.map Grid.ofRows
private theorem box27768_7_gram36_run32_eq : (box27768_7_gram36_run0.bind (run row27768Orientation.signs 32 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1)) = box27768_7_gram36_run32 := by decide +kernel

private def box27768_7_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram36_run32.bind (run row27768Orientation.signs 26 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273))).map Grid.toRows)
private def box27768_7_gram36_run64 : Option (Grid 12) := box27768_7_gram36_run64Rows.map Grid.ofRows
private theorem box27768_7_gram36_run64_eq : (box27768_7_gram36_run32.bind (run row27768Orientation.signs 26 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273)) = box27768_7_gram36_run64 := by decide +kernel

private theorem box27768_7_gram36_run : box27768_7_gram35_left.bind (run row27768Orientation.signs 90 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1a2718271862173219650964095407154827392539053753287a18271732143509540715490536352615260526342604275324051423153214350954053105210) = box27768_7_gram36_run64 :=
  run_from_eq row27768Orientation.signs 32 58 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1a2718271862173219650964095407154827392539053753287a18271732143509540715490536352615260526342604275324051423153214350954053105210 box27768_7_gram36_run0_eq (run_from_eq row27768Orientation.signs 32 26 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1 box27768_7_gram36_run32_eq (box27768_7_gram36_run64_eq))

def box27768_7_gram36 : Tree 12 := .close 90 0x3286826585938673526398627632965086b996b863a898b6a6856084859398328490864086b964b996b898b684a5806485938273a653849096508640954086b964b998b684a5a475859384938093925390539832753280328621a32173219650954086b998b671548273925390539832753287a1a2718271862173219650964095407154827392539053753287a18271732143509540715490536352615260526342604275324051423153214350954053105210
private theorem box27768_7_gram36_checked : box27768_7_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram36_run (by decide +kernel)

private def box27768_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram35_right.bind (run row27768Orientation.signs 4 0x8273764242515210))).map Grid.toRows)
private def box27768_7_gram37_run0 : Option (Grid 12) := box27768_7_gram37_run0Rows.map Grid.ofRows
private theorem box27768_7_gram37_run0_eq : (box27768_7_gram35_right.bind (run row27768Orientation.signs 4 0x8273764242515210)) = box27768_7_gram37_run0 := by decide +kernel

private theorem box27768_7_gram37_run : box27768_7_gram35_right.bind (run row27768Orientation.signs 4 0x8273764242515210) = box27768_7_gram37_run0 :=
  box27768_7_gram37_run0_eq

private def box27768_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram37_run0 0 0 0 5 (105039384137632) false).map Grid.toRows)
private def box27768_7_gram37_left : Option (Grid 12) := box27768_7_gram37_leftRows.map Grid.ofRows
private theorem box27768_7_gram37_left_eq : splitChild? row27768Orientation.signs box27768_7_gram37_run0 0 0 0 5 (105039384137632) false = box27768_7_gram37_left := by decide +kernel

private def box27768_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram37_run0 0 0 0 5 (105039384137632) true).map Grid.toRows)
private def box27768_7_gram37_right : Option (Grid 12) := box27768_7_gram37_rightRows.map Grid.ofRows
private theorem box27768_7_gram37_right_eq : splitChild? row27768Orientation.signs box27768_7_gram37_run0 0 0 0 5 (105039384137632) true = box27768_7_gram37_right := by decide +kernel

private def box27768_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram37_left.bind (run row27768Orientation.signs 22 0x63b996b8b39898b6983286719650635096409540925390536352615260527642604240514231435053105210))).map Grid.toRows)
private def box27768_7_gram38_run0 : Option (Grid 12) := box27768_7_gram38_run0Rows.map Grid.ofRows
private theorem box27768_7_gram38_run0_eq : (box27768_7_gram37_left.bind (run row27768Orientation.signs 22 0x63b996b8b39898b6983286719650635096409540925390536352615260527642604240514231435053105210)) = box27768_7_gram38_run0 := by decide +kernel

private theorem box27768_7_gram38_run : box27768_7_gram37_left.bind (run row27768Orientation.signs 22 0x63b996b8b39898b6983286719650635096409540925390536352615260527642604240514231435053105210) = box27768_7_gram38_run0 :=
  box27768_7_gram38_run0_eq

def box27768_7_gram38 : Tree 12 := .close 22 0x63b996b8b39898b6983286719650635096409540925390536352615260527642604240514231435053105210
private theorem box27768_7_gram38_checked : box27768_7_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram38_run (by decide +kernel)

private def box27768_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram37_right.bind (run row27768Orientation.signs 20 0x63b996b8b39898b69832867176219640715492539053635261526052753282a1a251405153105210))).map Grid.toRows)
private def box27768_7_gram39_run0 : Option (Grid 12) := box27768_7_gram39_run0Rows.map Grid.ofRows
private theorem box27768_7_gram39_run0_eq : (box27768_7_gram37_right.bind (run row27768Orientation.signs 20 0x63b996b8b39898b69832867176219640715492539053635261526052753282a1a251405153105210)) = box27768_7_gram39_run0 := by decide +kernel

private theorem box27768_7_gram39_run : box27768_7_gram37_right.bind (run row27768Orientation.signs 20 0x63b996b8b39898b69832867176219640715492539053635261526052753282a1a251405153105210) = box27768_7_gram39_run0 :=
  box27768_7_gram39_run0_eq

def box27768_7_gram39 : Tree 12 := .close 20 0x63b996b8b39898b69832867176219640715492539053635261526052753282a1a251405153105210
private theorem box27768_7_gram39_checked : box27768_7_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram39_run (by decide +kernel)

def box27768_7_gram37 : Tree 12 := .split 4 0x8273764242515210 0 5 (105039384137632) box27768_7_gram38 box27768_7_gram39
private theorem box27768_7_gram37_checked : box27768_7_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram37_run box27768_7_gram37_left_eq box27768_7_gram37_right_eq box27768_7_gram38_checked box27768_7_gram39_checked

def box27768_7_gram35 : Tree 12 := .split 9 0x6320732173a1a321a271a251425140515210 0 5 (93938975396271) box27768_7_gram36 box27768_7_gram37
private theorem box27768_7_gram35_checked : box27768_7_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram35_run box27768_7_gram35_left_eq box27768_7_gram35_right_eq box27768_7_gram36_checked box27768_7_gram37_checked

def box27768_7_gram29 : Tree 12 := .split 13 0x2130321050212130321021303210213032102130321021303210 0 5 (71738157913549) box27768_7_gram30 box27768_7_gram35
theorem box27768_7_gram29_checked : box27768_7_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram29_run box27768_7_gram29_left_eq box27768_7_gram29_right_eq box27768_7_gram30_checked box27768_7_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
