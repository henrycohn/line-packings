module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds

/-! # Gram checks for row 27768 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram1_right.bind (run row27768Orientation.signs 13 0x4351532152103210213032105021213032102130321021303210))).map Grid.toRows)
private def box27768_6_gram29_run0 : Option (Grid 12) := box27768_6_gram29_run0Rows.map Grid.ofRows
private theorem box27768_6_gram29_run0_eq : (box27768_6_gram1_right.bind (run row27768Orientation.signs 13 0x4351532152103210213032105021213032102130321021303210)) = box27768_6_gram29_run0 := by decide +kernel

private theorem box27768_6_gram29_run : box27768_6_gram1_right.bind (run row27768Orientation.signs 13 0x4351532152103210213032105021213032102130321021303210) = box27768_6_gram29_run0 :=
  box27768_6_gram29_run0_eq

private def box27768_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram29_run0 0 0 0 5 (70749107952831) false).map Grid.toRows)
private def box27768_6_gram29_left : Option (Grid 12) := box27768_6_gram29_leftRows.map Grid.ofRows
private theorem box27768_6_gram29_left_eq : splitChild? row27768Orientation.signs box27768_6_gram29_run0 0 0 0 5 (70749107952831) false = box27768_6_gram29_left := by decide +kernel

private def box27768_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram29_run0 0 0 0 5 (70749107952831) true).map Grid.toRows)
private def box27768_6_gram29_right : Option (Grid 12) := box27768_6_gram29_rightRows.map Grid.ofRows
private theorem box27768_6_gram29_right_eq : splitChild? row27768Orientation.signs box27768_6_gram29_run0 0 0 0 5 (70749107952831) true = box27768_6_gram29_right := by decide +kernel

private def box27768_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram29_left.bind (run row27768Orientation.signs 32 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a3217321702143509540715482739253905375324031732143509540a28771547054827390536372753240317321732070546352764243514251403175215321435095405210))).map Grid.toRows)
private def box27768_6_gram30_run0 : Option (Grid 12) := box27768_6_gram30_run0Rows.map Grid.ofRows
private theorem box27768_6_gram30_run0_eq : (box27768_6_gram29_left.bind (run row27768Orientation.signs 32 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a3217321702143509540715482739253905375324031732143509540a28771547054827390536372753240317321732070546352764243514251403175215321435095405210)) = box27768_6_gram30_run0 := by decide +kernel

private def box27768_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram30_run0.bind (run row27768Orientation.signs 22 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a32173217021))).map Grid.toRows)
private def box27768_6_gram30_run32 : Option (Grid 12) := box27768_6_gram30_run32Rows.map Grid.ofRows
private theorem box27768_6_gram30_run32_eq : (box27768_6_gram30_run0.bind (run row27768Orientation.signs 22 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a32173217021)) = box27768_6_gram30_run32 := by decide +kernel

private theorem box27768_6_gram30_run : box27768_6_gram29_left.bind (run row27768Orientation.signs 54 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a3217321702143509540715482739253905375324031732143509540a28771547054827390536372753240317321732070546352764243514251403175215321435095405210) = box27768_6_gram30_run32 :=
  run_from_eq row27768Orientation.signs 32 22 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a3217321702143509540715482739253905375324031732143509540a28771547054827390536372753240317321732070546352764243514251403175215321435095405210 box27768_6_gram30_run0_eq (box27768_6_gram30_run32_eq)

private def box27768_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram30_run32 0 0 0 5 (48399971486767) false).map Grid.toRows)
private def box27768_6_gram30_left : Option (Grid 12) := box27768_6_gram30_leftRows.map Grid.ofRows
private theorem box27768_6_gram30_left_eq : splitChild? row27768Orientation.signs box27768_6_gram30_run32 0 0 0 5 (48399971486767) false = box27768_6_gram30_left := by decide +kernel

private def box27768_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram30_run32 0 0 0 5 (48399971486767) true).map Grid.toRows)
private def box27768_6_gram30_right : Option (Grid 12) := box27768_6_gram30_rightRows.map Grid.ofRows
private theorem box27768_6_gram30_right_eq : splitChild? row27768Orientation.signs box27768_6_gram30_run32 0 0 0 5 (48399971486767) true = box27768_6_gram30_right := by decide +kernel

private def box27768_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram30_left.bind (run row27768Orientation.signs 32 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5b495a195b26471548593a983b0838673925391539053b362b062a952a35263526052763275324251805140515341403185215021635043509250915095405210))).map Grid.toRows)
private def box27768_6_gram31_run0 : Option (Grid 12) := box27768_6_gram31_run0Rows.map Grid.ofRows
private theorem box27768_6_gram31_run0_eq : (box27768_6_gram30_left.bind (run row27768Orientation.signs 32 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5b495a195b26471548593a983b0838673925391539053b362b062a952a35263526052763275324251805140515341403185215021635043509250915095405210)) = box27768_6_gram31_run0 := by decide +kernel

private def box27768_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram31_run0.bind (run row27768Orientation.signs 24 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5))).map Grid.toRows)
private def box27768_6_gram31_run32 : Option (Grid 12) := box27768_6_gram31_run32Rows.map Grid.ofRows
private theorem box27768_6_gram31_run32_eq : (box27768_6_gram31_run0.bind (run row27768Orientation.signs 24 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5)) = box27768_6_gram31_run32 := by decide +kernel

private theorem box27768_6_gram31_run : box27768_6_gram30_left.bind (run row27768Orientation.signs 56 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5b495a195b26471548593a983b0838673925391539053b362b062a952a35263526052763275324251805140515341403185215021635043509250915095405210) = box27768_6_gram31_run32 :=
  run_from_eq row27768Orientation.signs 32 24 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5b495a195b26471548593a983b0838673925391539053b362b062a952a35263526052763275324251805140515341403185215021635043509250915095405210 box27768_6_gram31_run0_eq (box27768_6_gram31_run32_eq)

def box27768_6_gram31 : Tree 12 := .close 56 0xb87686b4b7648493b783867363826372b362635286327632843287a153417321b490435086b982b996b8b39898a582a5b495a195b26471548593a983b0838673925391539053b362b062a952a35263526052763275324251805140515341403185215021635043509250915095405210
private theorem box27768_6_gram31_checked : box27768_6_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram31_run (by decide +kernel)

private def box27768_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram30_right.bind (run row27768Orientation.signs 17 0xb08390538032954082b99253905398329540b2649253905360424051423143509540))).map Grid.toRows)
private def box27768_6_gram32_run0 : Option (Grid 12) := box27768_6_gram32_run0Rows.map Grid.ofRows
private theorem box27768_6_gram32_run0_eq : (box27768_6_gram30_right.bind (run row27768Orientation.signs 17 0xb08390538032954082b99253905398329540b2649253905360424051423143509540)) = box27768_6_gram32_run0 := by decide +kernel

private theorem box27768_6_gram32_run : box27768_6_gram30_right.bind (run row27768Orientation.signs 17 0xb08390538032954082b99253905398329540b2649253905360424051423143509540) = box27768_6_gram32_run0 :=
  box27768_6_gram32_run0_eq

private def box27768_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram32_run0 0 0 0 5 (59574539719799) false).map Grid.toRows)
private def box27768_6_gram32_left : Option (Grid 12) := box27768_6_gram32_leftRows.map Grid.ofRows
private theorem box27768_6_gram32_left_eq : splitChild? row27768Orientation.signs box27768_6_gram32_run0 0 0 0 5 (59574539719799) false = box27768_6_gram32_left := by decide +kernel

private def box27768_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram32_run0 0 0 0 5 (59574539719799) true).map Grid.toRows)
private def box27768_6_gram32_right : Option (Grid 12) := box27768_6_gram32_rightRows.map Grid.ofRows
private theorem box27768_6_gram32_right_eq : splitChild? row27768Orientation.signs box27768_6_gram32_run0 0 0 0 5 (59574539719799) true = box27768_6_gram32_right := by decide +kernel

private def box27768_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram32_left.bind (run row27768Orientation.signs 32 0x6382635086b982b996b898b698a596b48593a9838673827363726072a952a352763287a1a2717321b490965092509540213086b9b4957154705481939053b062635260529832753240519650925032509150954053105210))).map Grid.toRows)
private def box27768_6_gram33_run0 : Option (Grid 12) := box27768_6_gram33_run0Rows.map Grid.ofRows
private theorem box27768_6_gram33_run0_eq : (box27768_6_gram32_left.bind (run row27768Orientation.signs 32 0x6382635086b982b996b898b698a596b48593a9838673827363726072a952a352763287a1a2717321b490965092509540213086b9b4957154705481939053b062635260529832753240519650925032509150954053105210)) = box27768_6_gram33_run0 := by decide +kernel

private def box27768_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram33_run0.bind (run row27768Orientation.signs 12 0x6382635086b982b996b898b698a596b48593a98386738273))).map Grid.toRows)
private def box27768_6_gram33_run32 : Option (Grid 12) := box27768_6_gram33_run32Rows.map Grid.ofRows
private theorem box27768_6_gram33_run32_eq : (box27768_6_gram33_run0.bind (run row27768Orientation.signs 12 0x6382635086b982b996b898b698a596b48593a98386738273)) = box27768_6_gram33_run32 := by decide +kernel

private theorem box27768_6_gram33_run : box27768_6_gram32_left.bind (run row27768Orientation.signs 44 0x6382635086b982b996b898b698a596b48593a9838673827363726072a952a352763287a1a2717321b490965092509540213086b9b4957154705481939053b062635260529832753240519650925032509150954053105210) = box27768_6_gram33_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0x6382635086b982b996b898b698a596b48593a9838673827363726072a952a352763287a1a2717321b490965092509540213086b9b4957154705481939053b062635260529832753240519650925032509150954053105210 box27768_6_gram33_run0_eq (box27768_6_gram33_run32_eq)

def box27768_6_gram33 : Tree 12 := .close 44 0x6382635086b982b996b898b698a596b48593a9838673827363726072a952a352763287a1a2717321b490965092509540213086b9b4957154705481939053b062635260529832753240519650925032509150954053105210
private theorem box27768_6_gram33_checked : box27768_6_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram33_run (by decide +kernel)

private def box27768_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram32_right.bind (run row27768Orientation.signs 32 0x826586b4859384938273843287a182717321b4906450435086b996b87154819386739053b0626352605298327532405142319650435092509150954053105210))).map Grid.toRows)
private def box27768_6_gram34_run0 : Option (Grid 12) := box27768_6_gram34_run0Rows.map Grid.ofRows
private theorem box27768_6_gram34_run0_eq : (box27768_6_gram32_right.bind (run row27768Orientation.signs 32 0x826586b4859384938273843287a182717321b4906450435086b996b87154819386739053b0626352605298327532405142319650435092509150954053105210)) = box27768_6_gram34_run0 := by decide +kernel

private theorem box27768_6_gram34_run : box27768_6_gram32_right.bind (run row27768Orientation.signs 32 0x826586b4859384938273843287a182717321b4906450435086b996b87154819386739053b0626352605298327532405142319650435092509150954053105210) = box27768_6_gram34_run0 :=
  box27768_6_gram34_run0_eq

def box27768_6_gram34 : Tree 12 := .close 32 0x826586b4859384938273843287a182717321b4906450435086b996b87154819386739053b0626352605298327532405142319650435092509150954053105210
private theorem box27768_6_gram34_checked : box27768_6_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram34_run (by decide +kernel)

def box27768_6_gram32 : Tree 12 := .split 17 0xb08390538032954082b99253905398329540b2649253905360424051423143509540 0 5 (59574539719799) box27768_6_gram33 box27768_6_gram34
private theorem box27768_6_gram32_checked : box27768_6_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram32_run box27768_6_gram32_left_eq box27768_6_gram32_right_eq box27768_6_gram33_checked box27768_6_gram34_checked

def box27768_6_gram30 : Tree 12 := .split 54 0x6372a27173219640b264715485938273a953905360726042983276327532803287a142314031a3217321702143509540715482739253905375324031732143509540a28771547054827390536372753240317321732070546352764243514251403175215321435095405210 0 5 (48399971486767) box27768_6_gram31 box27768_6_gram32
private theorem box27768_6_gram30_checked : box27768_6_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram30_run box27768_6_gram30_left_eq box27768_6_gram30_right_eq box27768_6_gram31_checked box27768_6_gram32_checked

private def box27768_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram29_right.bind (run row27768Orientation.signs 11 0x632080328273732173a8a321a271a251425140515210))).map Grid.toRows)
private def box27768_6_gram35_run0 : Option (Grid 12) := box27768_6_gram35_run0Rows.map Grid.ofRows
private theorem box27768_6_gram35_run0_eq : (box27768_6_gram29_right.bind (run row27768Orientation.signs 11 0x632080328273732173a8a321a271a251425140515210)) = box27768_6_gram35_run0 := by decide +kernel

private theorem box27768_6_gram35_run : box27768_6_gram29_right.bind (run row27768Orientation.signs 11 0x632080328273732173a8a321a271a251425140515210) = box27768_6_gram35_run0 :=
  box27768_6_gram35_run0_eq

private def box27768_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram35_run0 0 0 0 5 (93098244418894) false).map Grid.toRows)
private def box27768_6_gram35_left : Option (Grid 12) := box27768_6_gram35_leftRows.map Grid.ofRows
private theorem box27768_6_gram35_left_eq : splitChild? row27768Orientation.signs box27768_6_gram35_run0 0 0 0 5 (93098244418894) false = box27768_6_gram35_left := by decide +kernel

private def box27768_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram35_run0 0 0 0 5 (93098244418894) true).map Grid.toRows)
private def box27768_6_gram35_right : Option (Grid 12) := box27768_6_gram35_rightRows.map Grid.ofRows
private theorem box27768_6_gram35_right_eq : splitChild? row27768Orientation.signs box27768_6_gram35_run0 0 0 0 5 (93098244418894) true = box27768_6_gram35_right := by decide +kernel

private def box27768_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram35_left.bind (run row27768Orientation.signs 32 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b68493827392539053983287a182718621732196509640864095407154849392539053635261526052764263426042753284324051423153214350954053105210))).map Grid.toRows)
private def box27768_6_gram36_run0 : Option (Grid 12) := box27768_6_gram36_run0Rows.map Grid.ofRows
private theorem box27768_6_gram36_run0_eq : (box27768_6_gram35_left.bind (run row27768Orientation.signs 32 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b68493827392539053983287a182718621732196509640864095407154849392539053635261526052764263426042753284324051423153214350954053105210)) = box27768_6_gram36_run0 := by decide +kernel

private def box27768_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram36_run0.bind (run row27768Orientation.signs 28 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b6))).map Grid.toRows)
private def box27768_6_gram36_run32 : Option (Grid 12) := box27768_6_gram36_run32Rows.map Grid.ofRows
private theorem box27768_6_gram36_run32_eq : (box27768_6_gram36_run0.bind (run row27768Orientation.signs 28 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b6)) = box27768_6_gram36_run32 := by decide +kernel

private theorem box27768_6_gram36_run : box27768_6_gram35_left.bind (run row27768Orientation.signs 60 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b68493827392539053983287a182718621732196509640864095407154849392539053635261526052764263426042753284324051423153214350954053105210) = box27768_6_gram36_run32 :=
  run_from_eq row27768Orientation.signs 32 28 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b68493827392539053983287a182718621732196509640864095407154849392539053635261526052764263426042753284324051423153214350954053105210 box27768_6_gram36_run0_eq (box27768_6_gram36_run32_eq)

def box27768_6_gram36 : Tree 12 := .close 60 0x86328261862186b963b996b8b398618798b68265859398329650864086b964b998b692539053983284328032862184909650954086b998b68493827392539053983287a182718621732196509640864095407154849392539053635261526052764263426042753284324051423153214350954053105210
private theorem box27768_6_gram36_checked : box27768_6_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram36_run (by decide +kernel)

private def box27768_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram35_right.bind (run row27768Orientation.signs 32 0x80328490964098b6864084a58064857382739053732184909640954098b684a5a475715485739053983275328032867182717621964095409253905361526052764260424251405153105210))).map Grid.toRows)
private def box27768_6_gram37_run0 : Option (Grid 12) := box27768_6_gram37_run0Rows.map Grid.ofRows
private theorem box27768_6_gram37_run0_eq : (box27768_6_gram35_right.bind (run row27768Orientation.signs 32 0x80328490964098b6864084a58064857382739053732184909640954098b684a5a475715485739053983275328032867182717621964095409253905361526052764260424251405153105210)) = box27768_6_gram37_run0 := by decide +kernel

private def box27768_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram37_run0.bind (run row27768Orientation.signs 6 0x80328490964098b6864084a5))).map Grid.toRows)
private def box27768_6_gram37_run32 : Option (Grid 12) := box27768_6_gram37_run32Rows.map Grid.ofRows
private theorem box27768_6_gram37_run32_eq : (box27768_6_gram37_run0.bind (run row27768Orientation.signs 6 0x80328490964098b6864084a5)) = box27768_6_gram37_run32 := by decide +kernel

private theorem box27768_6_gram37_run : box27768_6_gram35_right.bind (run row27768Orientation.signs 38 0x80328490964098b6864084a58064857382739053732184909640954098b684a5a475715485739053983275328032867182717621964095409253905361526052764260424251405153105210) = box27768_6_gram37_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x80328490964098b6864084a58064857382739053732184909640954098b684a5a475715485739053983275328032867182717621964095409253905361526052764260424251405153105210 box27768_6_gram37_run0_eq (box27768_6_gram37_run32_eq)

private def box27768_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram37_run32 0 0 0 5 (104272812651926) false).map Grid.toRows)
private def box27768_6_gram37_left : Option (Grid 12) := box27768_6_gram37_leftRows.map Grid.ofRows
private theorem box27768_6_gram37_left_eq : splitChild? row27768Orientation.signs box27768_6_gram37_run32 0 0 0 5 (104272812651926) false = box27768_6_gram37_left := by decide +kernel

private def box27768_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram37_run32 0 0 0 5 (104272812651926) true).map Grid.toRows)
private def box27768_6_gram37_right : Option (Grid 12) := box27768_6_gram37_rightRows.map Grid.ofRows
private theorem box27768_6_gram37_right_eq : splitChild? row27768Orientation.signs box27768_6_gram37_run32 0 0 0 5 (104272812651926) true = box27768_6_gram37_right := by decide +kernel

private def box27768_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram37_left.bind (run row27768Orientation.signs 32 0x409898b68476806490539832863276328432803287a182619650645063509640864095408230732086b963b9b39898b684a5709480647154857397539253905363526152605260427532405142319650645043508640954053105210))).map Grid.toRows)
private def box27768_6_gram38_run0 : Option (Grid 12) := box27768_6_gram38_run0Rows.map Grid.ofRows
private theorem box27768_6_gram38_run0_eq : (box27768_6_gram37_left.bind (run row27768Orientation.signs 32 0x409898b68476806490539832863276328432803287a182619650645063509640864095408230732086b963b9b39898b684a5709480647154857397539253905363526152605260427532405142319650645043508640954053105210)) = box27768_6_gram38_run0 := by decide +kernel

private def box27768_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram38_run0.bind (run row27768Orientation.signs 14 0x409898b68476806490539832863276328432803287a1826196506450))).map Grid.toRows)
private def box27768_6_gram38_run32 : Option (Grid 12) := box27768_6_gram38_run32Rows.map Grid.ofRows
private theorem box27768_6_gram38_run32_eq : (box27768_6_gram38_run0.bind (run row27768Orientation.signs 14 0x409898b68476806490539832863276328432803287a1826196506450)) = box27768_6_gram38_run32 := by decide +kernel

private theorem box27768_6_gram38_run : box27768_6_gram37_left.bind (run row27768Orientation.signs 46 0x409898b68476806490539832863276328432803287a182619650645063509640864095408230732086b963b9b39898b684a5709480647154857397539253905363526152605260427532405142319650645043508640954053105210) = box27768_6_gram38_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0x409898b68476806490539832863276328432803287a182619650645063509640864095408230732086b963b9b39898b684a5709480647154857397539253905363526152605260427532405142319650645043508640954053105210 box27768_6_gram38_run0_eq (box27768_6_gram38_run32_eq)

def box27768_6_gram38 : Tree 12 := .close 46 0x409898b68476806490539832863276328432803287a182619650645063509640864095408230732086b963b9b39898b684a5709480647154857397539253905363526152605260427532405142319650645043508640954053105210
private theorem box27768_6_gram38_checked : box27768_6_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram38_run (by decide +kernel)

private def box27768_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram37_right.bind (run row27768Orientation.signs 14 0x63b996b8b39898b68671762196507154905363526152605275325210))).map Grid.toRows)
private def box27768_6_gram39_run0 : Option (Grid 12) := box27768_6_gram39_run0Rows.map Grid.ofRows
private theorem box27768_6_gram39_run0_eq : (box27768_6_gram37_right.bind (run row27768Orientation.signs 14 0x63b996b8b39898b68671762196507154905363526152605275325210)) = box27768_6_gram39_run0 := by decide +kernel

private theorem box27768_6_gram39_run : box27768_6_gram37_right.bind (run row27768Orientation.signs 14 0x63b996b8b39898b68671762196507154905363526152605275325210) = box27768_6_gram39_run0 :=
  box27768_6_gram39_run0_eq

def box27768_6_gram39 : Tree 12 := .close 14 0x63b996b8b39898b68671762196507154905363526152605275325210
private theorem box27768_6_gram39_checked : box27768_6_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram39_run (by decide +kernel)

def box27768_6_gram37 : Tree 12 := .split 38 0x80328490964098b6864084a58064857382739053732184909640954098b684a5a475715485739053983275328032867182717621964095409253905361526052764260424251405153105210 0 5 (104272812651926) box27768_6_gram38 box27768_6_gram39
private theorem box27768_6_gram37_checked : box27768_6_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram37_run box27768_6_gram37_left_eq box27768_6_gram37_right_eq box27768_6_gram38_checked box27768_6_gram39_checked

def box27768_6_gram35 : Tree 12 := .split 11 0x632080328273732173a8a321a271a251425140515210 0 5 (93098244418894) box27768_6_gram36 box27768_6_gram37
private theorem box27768_6_gram35_checked : box27768_6_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram35_run box27768_6_gram35_left_eq box27768_6_gram35_right_eq box27768_6_gram36_checked box27768_6_gram37_checked

def box27768_6_gram29 : Tree 12 := .split 13 0x4351532152103210213032105021213032102130321021303210 0 5 (70749107952831) box27768_6_gram30 box27768_6_gram35
theorem box27768_6_gram29_checked : box27768_6_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram29_run box27768_6_gram29_left_eq box27768_6_gram29_right_eq box27768_6_gram30_checked box27768_6_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
