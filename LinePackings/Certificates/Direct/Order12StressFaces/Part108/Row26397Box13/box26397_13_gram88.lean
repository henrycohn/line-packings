module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

/-! # Gram checks for row 26397 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_13_gram88_run : box26397_13_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram22_right

private def box26397_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram22_right 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box26397_13_gram88_left : Option (Grid 12) := box26397_13_gram88_leftRows.map Grid.ofRows
private theorem box26397_13_gram88_left_eq : splitChild? row26397Orientation.signs box26397_13_gram22_right 0 0 4 7 (-73001715535640) false = box26397_13_gram88_left := by decide +kernel

private def box26397_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram22_right 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box26397_13_gram88_right : Option (Grid 12) := box26397_13_gram88_rightRows.map Grid.ofRows
private theorem box26397_13_gram88_right_eq : splitChild? row26397Orientation.signs box26397_13_gram22_right 0 0 4 7 (-73001715535640) true = box26397_13_gram88_right := by decide +kernel

private theorem box26397_13_gram89_run : box26397_13_gram88_left.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram88_left :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram88_left

private def box26397_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram88_left 0 0 2 4 (-66640561284904) false).map Grid.toRows)
private def box26397_13_gram89_left : Option (Grid 12) := box26397_13_gram89_leftRows.map Grid.ofRows
private theorem box26397_13_gram89_left_eq : splitChild? row26397Orientation.signs box26397_13_gram88_left 0 0 2 4 (-66640561284904) false = box26397_13_gram89_left := by decide +kernel

private def box26397_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram88_left 0 0 2 4 (-66640561284904) true).map Grid.toRows)
private def box26397_13_gram89_right : Option (Grid 12) := box26397_13_gram89_rightRows.map Grid.ofRows
private theorem box26397_13_gram89_right_eq : splitChild? row26397Orientation.signs box26397_13_gram88_left 0 0 2 4 (-66640561284904) true = box26397_13_gram89_right := by decide +kernel

private theorem box26397_13_gram90_run : box26397_13_gram89_left.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram89_left :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram89_left

private def box26397_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram89_left 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26397_13_gram90_left : Option (Grid 12) := box26397_13_gram90_leftRows.map Grid.ofRows
private theorem box26397_13_gram90_left_eq : splitChild? row26397Orientation.signs box26397_13_gram89_left 0 0 4 7 (-95661427252296) false = box26397_13_gram90_left := by decide +kernel

private def box26397_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram89_left 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26397_13_gram90_right : Option (Grid 12) := box26397_13_gram90_rightRows.map Grid.ofRows
private theorem box26397_13_gram90_right_eq : splitChild? row26397Orientation.signs box26397_13_gram89_left 0 0 4 7 (-95661427252296) true = box26397_13_gram90_right := by decide +kernel

private def box26397_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram90_left.bind (run row26397Orientation.signs 6 0x916421606094967492747642))).map Grid.toRows)
private def box26397_13_gram91_run0 : Option (Grid 12) := box26397_13_gram91_run0Rows.map Grid.ofRows
private theorem box26397_13_gram91_run0_eq : (box26397_13_gram90_left.bind (run row26397Orientation.signs 6 0x916421606094967492747642)) = box26397_13_gram91_run0 := by decide +kernel

private theorem box26397_13_gram91_run : box26397_13_gram90_left.bind (run row26397Orientation.signs 6 0x916421606094967492747642) = box26397_13_gram91_run0 :=
  box26397_13_gram91_run0_eq

private def box26397_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram91_run0 0 0 2 4 (-86119695876192) false).map Grid.toRows)
private def box26397_13_gram91_left : Option (Grid 12) := box26397_13_gram91_leftRows.map Grid.ofRows
private theorem box26397_13_gram91_left_eq : splitChild? row26397Orientation.signs box26397_13_gram91_run0 0 0 2 4 (-86119695876192) false = box26397_13_gram91_left := by decide +kernel

private def box26397_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram91_run0 0 0 2 4 (-86119695876192) true).map Grid.toRows)
private def box26397_13_gram91_right : Option (Grid 12) := box26397_13_gram91_rightRows.map Grid.ofRows
private theorem box26397_13_gram91_right_eq : splitChild? row26397Orientation.signs box26397_13_gram91_run0 0 0 2 4 (-86119695876192) true = box26397_13_gram91_right := by decide +kernel

private def box26397_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram91_left.bind (run row26397Orientation.signs 32 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460213071203210b3877364a2935293b061b96063403240614021403210b076219491646042b47184717160714061406072b9627042639470949674927476429042))).map Grid.toRows)
private def box26397_13_gram92_run0 : Option (Grid 12) := box26397_13_gram92_run0Rows.map Grid.ofRows
private theorem box26397_13_gram92_run0_eq : (box26397_13_gram91_left.bind (run row26397Orientation.signs 32 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460213071203210b3877364a2935293b061b96063403240614021403210b076219491646042b47184717160714061406072b9627042639470949674927476429042)) = box26397_13_gram92_run0 := by decide +kernel

private def box26397_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram92_run0.bind (run row26397Orientation.signs 32 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460))).map Grid.toRows)
private def box26397_13_gram92_run32 : Option (Grid 12) := box26397_13_gram92_run32Rows.map Grid.ofRows
private theorem box26397_13_gram92_run32_eq : (box26397_13_gram92_run0.bind (run row26397Orientation.signs 32 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460)) = box26397_13_gram92_run32 := by decide +kernel

private def box26397_13_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram92_run32.bind (run row26397Orientation.signs 13 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97))).map Grid.toRows)
private def box26397_13_gram92_run64 : Option (Grid 12) := box26397_13_gram92_run64Rows.map Grid.ofRows
private theorem box26397_13_gram92_run64_eq : (box26397_13_gram92_run32.bind (run row26397Orientation.signs 13 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97)) = box26397_13_gram92_run64 := by decide +kernel

private theorem box26397_13_gram92_run : box26397_13_gram91_left.bind (run row26397Orientation.signs 77 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460213071203210b3877364a2935293b061b96063403240614021403210b076219491646042b47184717160714061406072b9627042639470949674927476429042) = box26397_13_gram92_run64 :=
  run_from_eq row26397Orientation.signs 32 45 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460213071203210b3877364a2935293b061b96063403240614021403210b076219491646042b47184717160714061406072b9627042639470949674927476429042 box26397_13_gram92_run0_eq (run_from_eq row26397Orientation.signs 32 13 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460 box26397_13_gram92_run32_eq (box26397_13_gram92_run64_eq))

private def box26397_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram92_run64 0 0 4 7 (-106991283110624) false).map Grid.toRows)
private def box26397_13_gram92_left : Option (Grid 12) := box26397_13_gram92_leftRows.map Grid.ofRows
private theorem box26397_13_gram92_left_eq : splitChild? row26397Orientation.signs box26397_13_gram92_run64 0 0 4 7 (-106991283110624) false = box26397_13_gram92_left := by decide +kernel

private def box26397_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram92_run64 0 0 4 7 (-106991283110624) true).map Grid.toRows)
private def box26397_13_gram92_right : Option (Grid 12) := box26397_13_gram92_rightRows.map Grid.ofRows
private theorem box26397_13_gram92_right_eq : splitChild? row26397Orientation.signs box26397_13_gram92_run64 0 0 4 7 (-106991283110624) true = box26397_13_gram92_right := by decide +kernel

private def box26397_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram92_left.bind (run row26397Orientation.signs 32 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a7849674827376426042953275328432a132713282404210321075a9a4b8b7a8ba97b497a497b9a5a794a784b97492747364529376429532a4328432634082402130))).map Grid.toRows)
private def box26397_13_gram93_run0 : Option (Grid 12) := box26397_13_gram93_run0Rows.map Grid.ofRows
private theorem box26397_13_gram93_run0_eq : (box26397_13_gram92_left.bind (run row26397Orientation.signs 32 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a7849674827376426042953275328432a132713282404210321075a9a4b8b7a8ba97b497a497b9a5a794a784b97492747364529376429532a4328432634082402130)) = box26397_13_gram93_run0 := by decide +kernel

private def box26397_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram93_run0.bind (run row26397Orientation.signs 22 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a784))).map Grid.toRows)
private def box26397_13_gram93_run32 : Option (Grid 12) := box26397_13_gram93_run32Rows.map Grid.ofRows
private theorem box26397_13_gram93_run32_eq : (box26397_13_gram93_run0.bind (run row26397Orientation.signs 22 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a784)) = box26397_13_gram93_run32 := by decide +kernel

private theorem box26397_13_gram93_run : box26397_13_gram92_left.bind (run row26397Orientation.signs 54 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a7849674827376426042953275328432a132713282404210321075a9a4b8b7a8ba97b497a497b9a5a794a784b97492747364529376429532a4328432634082402130) = box26397_13_gram93_run32 :=
  run_from_eq row26397Orientation.signs 32 22 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a7849674827376426042953275328432a132713282404210321075a9a4b8b7a8ba97b497a497b9a5a794a784b97492747364529376429532a4328432634082402130 box26397_13_gram93_run0_eq (box26397_13_gram93_run32_eq)

def box26397_13_gram93 : Tree 12 := .close 54 0xb1a771a6a796a6b5a1b5a794ba84a674843265b16571614075a9a4b8a697b497a497b476b9a5b1a5a794a7849674827376426042953275328432a132713282404210321075a9a4b8b7a8ba97b497a497b9a5a794a784b97492747364529376429532a4328432634082402130
private theorem box26397_13_gram93_checked : box26397_13_gram93.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram93_run (by decide +kernel)

private def box26397_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram92_right.bind (run row26397Orientation.signs 32 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042953275328432a13286718271ba90a490b9606340712042103210a4b8ba97a497b476b9a5b97496749274907475a3a0437642a04270428432b061824061402130))).map Grid.toRows)
private def box26397_13_gram94_run0 : Option (Grid 12) := box26397_13_gram94_run0Rows.map Grid.ofRows
private theorem box26397_13_gram94_run0_eq : (box26397_13_gram92_right.bind (run row26397Orientation.signs 32 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042953275328432a13286718271ba90a490b9606340712042103210a4b8ba97a497b476b9a5b97496749274907475a3a0437642a04270428432b061824061402130)) = box26397_13_gram94_run0 := by decide +kernel

private def box26397_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram94_run0.bind (run row26397Orientation.signs 32 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042))).map Grid.toRows)
private def box26397_13_gram94_run32 : Option (Grid 12) := box26397_13_gram94_run32Rows.map Grid.ofRows
private theorem box26397_13_gram94_run32_eq : (box26397_13_gram94_run0.bind (run row26397Orientation.signs 32 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042)) = box26397_13_gram94_run32 := by decide +kernel

private def box26397_13_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram94_run32.bind (run row26397Orientation.signs 24 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532))).map Grid.toRows)
private def box26397_13_gram94_run64 : Option (Grid 12) := box26397_13_gram94_run64Rows.map Grid.ofRows
private theorem box26397_13_gram94_run64_eq : (box26397_13_gram94_run32.bind (run row26397Orientation.signs 24 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532)) = box26397_13_gram94_run64 := by decide +kernel

private theorem box26397_13_gram94_run : box26397_13_gram92_right.bind (run row26397Orientation.signs 88 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042953275328432a13286718271ba90a490b9606340712042103210a4b8ba97a497b476b9a5b97496749274907475a3a0437642a04270428432b061824061402130) = box26397_13_gram94_run64 :=
  run_from_eq row26397Orientation.signs 32 56 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042953275328432a13286718271ba90a490b9606340712042103210a4b8ba97a497b476b9a5b97496749274907475a3a0437642a04270428432b061824061402130 box26397_13_gram94_run0_eq (run_from_eq row26397Orientation.signs 32 24 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042 box26397_13_gram94_run32_eq (box26397_13_gram94_run64_eq))

def box26397_13_gram94 : Tree 12 := .close 88 0xa096a6b5a065a09465b150b16571b061a6b096b0b9a0a69075a9a4b8b476b076b1a5a065a794a194a094a78495327532a132713265b150b16571b061a690a4909140614075a9a6b8a4b8b7a8ba97b497b476b9a5b1a5a794a7849674927491747364a2935293a0437642a04290426042953275328432a13286718271ba90a490b9606340712042103210a4b8ba97a497b476b9a5b97496749274907475a3a0437642a04270428432b061824061402130
private theorem box26397_13_gram94_checked : box26397_13_gram94.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram94_run (by decide +kernel)

def box26397_13_gram92 : Tree 12 := .split 77 0xa4b8ba97b9a5b1a5a784b460a4b8ba97b9a5a7849274a4b8ba97b9a5a7848043604295328432a132827142103210a4b8ba97b9a5a784a293953284327132213071203210b974b46021303210b084ba53a253804384328271b460213071203210b3877364a2935293b061b96063403240614021403210b076219491646042b47184717160714061406072b9627042639470949674927476429042 4 7 (-106991283110624) box26397_13_gram93 box26397_13_gram94
private theorem box26397_13_gram92_checked : box26397_13_gram92.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram92_run box26397_13_gram92_left_eq box26397_13_gram92_right_eq box26397_13_gram93_checked box26397_13_gram94_checked

private def box26397_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram91_right.bind (run row26397Orientation.signs 6 0x214021303240321021949274))).map Grid.toRows)
private def box26397_13_gram95_run0 : Option (Grid 12) := box26397_13_gram95_run0Rows.map Grid.ofRows
private theorem box26397_13_gram95_run0_eq : (box26397_13_gram91_right.bind (run row26397Orientation.signs 6 0x214021303240321021949274)) = box26397_13_gram95_run0 := by decide +kernel

private theorem box26397_13_gram95_run : box26397_13_gram91_right.bind (run row26397Orientation.signs 6 0x214021303240321021949274) = box26397_13_gram95_run0 :=
  box26397_13_gram95_run0_eq

def box26397_13_gram95 : Tree 12 := .close 6 0x214021303240321021949274
private theorem box26397_13_gram95_checked : box26397_13_gram95.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram95_run (by decide +kernel)

def box26397_13_gram91 : Tree 12 := .split 6 0x916421606094967492747642 2 4 (-86119695876192) box26397_13_gram92 box26397_13_gram95
private theorem box26397_13_gram91_checked : box26397_13_gram91.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram91_run box26397_13_gram91_left_eq box26397_13_gram91_right_eq box26397_13_gram92_checked box26397_13_gram95_checked

private def box26397_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram90_right.bind (run row26397Orientation.signs 4 0x9064967492747642))).map Grid.toRows)
private def box26397_13_gram96_run0 : Option (Grid 12) := box26397_13_gram96_run0Rows.map Grid.ofRows
private theorem box26397_13_gram96_run0_eq : (box26397_13_gram90_right.bind (run row26397Orientation.signs 4 0x9064967492747642)) = box26397_13_gram96_run0 := by decide +kernel

private theorem box26397_13_gram96_run : box26397_13_gram90_right.bind (run row26397Orientation.signs 4 0x9064967492747642) = box26397_13_gram96_run0 :=
  box26397_13_gram96_run0_eq

private def box26397_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram96_run0 0 0 2 4 (-86119695876192) false).map Grid.toRows)
private def box26397_13_gram96_left : Option (Grid 12) := box26397_13_gram96_leftRows.map Grid.ofRows
private theorem box26397_13_gram96_left_eq : splitChild? row26397Orientation.signs box26397_13_gram96_run0 0 0 2 4 (-86119695876192) false = box26397_13_gram96_left := by decide +kernel

private def box26397_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram96_run0 0 0 2 4 (-86119695876192) true).map Grid.toRows)
private def box26397_13_gram96_right : Option (Grid 12) := box26397_13_gram96_rightRows.map Grid.ofRows
private theorem box26397_13_gram96_right_eq : splitChild? row26397Orientation.signs box26397_13_gram96_run0 0 0 2 4 (-86119695876192) true = box26397_13_gram96_right := by decide +kernel

private def box26397_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram96_left.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671b47184718271327073409240914071406140913071307320967492749074736460727642704274207094907270966092b9629042639460949674927476422140))).map Grid.toRows)
private def box26397_13_gram97_run0 : Option (Grid 12) := box26397_13_gram97_run0Rows.map Grid.ofRows
private theorem box26397_13_gram97_run0_eq : (box26397_13_gram96_left.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671b47184718271327073409240914071406140913071307320967492749074736460727642704274207094907270966092b9629042639460949674927476422140)) = box26397_13_gram97_run0 := by decide +kernel

private def box26397_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram97_run0.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671))).map Grid.toRows)
private def box26397_13_gram97_run32 : Option (Grid 12) := box26397_13_gram97_run32Rows.map Grid.ofRows
private theorem box26397_13_gram97_run32_eq : (box26397_13_gram97_run0.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671)) = box26397_13_gram97_run32 := by decide +kernel

private def box26397_13_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram97_run32.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b4602130))).map Grid.toRows)
private def box26397_13_gram97_run64 : Option (Grid 12) := box26397_13_gram97_run64Rows.map Grid.ofRows
private theorem box26397_13_gram97_run64_eq : (box26397_13_gram97_run32.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b4602130)) = box26397_13_gram97_run64 := by decide +kernel

private def box26397_13_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram97_run64.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97))).map Grid.toRows)
private def box26397_13_gram97_run96 : Option (Grid 12) := box26397_13_gram97_run96Rows.map Grid.ofRows
private theorem box26397_13_gram97_run96_eq : (box26397_13_gram97_run64.bind (run row26397Orientation.signs 32 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97)) = box26397_13_gram97_run96 := by decide +kernel

private def box26397_13_gram97_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram97_run96.bind (run row26397Orientation.signs 27 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b460))).map Grid.toRows)
private def box26397_13_gram97_run128 : Option (Grid 12) := box26397_13_gram97_run128Rows.map Grid.ofRows
private theorem box26397_13_gram97_run128_eq : (box26397_13_gram97_run96.bind (run row26397Orientation.signs 27 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b460)) = box26397_13_gram97_run128 := by decide +kernel

private theorem box26397_13_gram97_run : box26397_13_gram96_left.bind (run row26397Orientation.signs 155 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671b47184718271327073409240914071406140913071307320967492749074736460727642704274207094907270966092b9629042639460949674927476422140) = box26397_13_gram97_run128 :=
  run_from_eq row26397Orientation.signs 32 123 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671b47184718271327073409240914071406140913071307320967492749074736460727642704274207094907270966092b9629042639460949674927476422140 box26397_13_gram97_run0_eq (run_from_eq row26397Orientation.signs 32 91 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671 box26397_13_gram97_run32_eq (run_from_eq row26397Orientation.signs 32 59 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b4602130 box26397_13_gram97_run64_eq (run_from_eq row26397Orientation.signs 32 27 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97 box26397_13_gram97_run96_eq (box26397_13_gram97_run128_eq))))

def box26397_13_gram97 : Tree 12 := .close 155 0xa960a650a6409640651090baa0b6a06550a4a094ba849674b0749074a054604276b165b150b165715471b061a6b0a690a490b960b4607420421075b9a4b8b9a8b7a8ba97b1a575a4a794a194a094a784b08498749174b074a0438043a042843254718271a490b960b460213071203210a4b8b9a8ba97b9a5b0849874b074a293ba6380439832a732953275328432b3718271a061b960b460213071203210a6b8b084ba74b074a2538043a4328432a1328271b460213071203210b387b165b084b0747364a6936593a2935293a253654380438432964063403240914061402140a697b4762174a793a293529390426042549175818671b47184718271327073409240914071406140913071307320967492749074736460727642704274207094907270966092b9629042639460949674927476422140
private theorem box26397_13_gram97_checked : box26397_13_gram97.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram97_run (by decide +kernel)

private def box26397_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram96_right.bind (run row26397Orientation.signs 8 0x74207042742070966094967476429042))).map Grid.toRows)
private def box26397_13_gram98_run0 : Option (Grid 12) := box26397_13_gram98_run0Rows.map Grid.ofRows
private theorem box26397_13_gram98_run0_eq : (box26397_13_gram96_right.bind (run row26397Orientation.signs 8 0x74207042742070966094967476429042)) = box26397_13_gram98_run0 := by decide +kernel

private theorem box26397_13_gram98_run : box26397_13_gram96_right.bind (run row26397Orientation.signs 8 0x74207042742070966094967476429042) = box26397_13_gram98_run0 :=
  box26397_13_gram98_run0_eq

def box26397_13_gram98 : Tree 12 := .close 8 0x74207042742070966094967476429042
private theorem box26397_13_gram98_checked : box26397_13_gram98.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram98_run (by decide +kernel)

def box26397_13_gram96 : Tree 12 := .split 4 0x9064967492747642 2 4 (-86119695876192) box26397_13_gram97 box26397_13_gram98
private theorem box26397_13_gram96_checked : box26397_13_gram96.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram96_run box26397_13_gram96_left_eq box26397_13_gram96_right_eq box26397_13_gram97_checked box26397_13_gram98_checked

def box26397_13_gram90 : Tree 12 := .split 0 0x0 4 7 (-95661427252296) box26397_13_gram91 box26397_13_gram96
private theorem box26397_13_gram90_checked : box26397_13_gram90.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram90_run box26397_13_gram90_left_eq box26397_13_gram90_right_eq box26397_13_gram91_checked box26397_13_gram96_checked

private def box26397_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram89_right.bind (run row26397Orientation.signs 4 0x3210216076426042))).map Grid.toRows)
private def box26397_13_gram99_run0 : Option (Grid 12) := box26397_13_gram99_run0Rows.map Grid.ofRows
private theorem box26397_13_gram99_run0_eq : (box26397_13_gram89_right.bind (run row26397Orientation.signs 4 0x3210216076426042)) = box26397_13_gram99_run0 := by decide +kernel

private theorem box26397_13_gram99_run : box26397_13_gram89_right.bind (run row26397Orientation.signs 4 0x3210216076426042) = box26397_13_gram99_run0 :=
  box26397_13_gram99_run0_eq

private def box26397_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram99_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box26397_13_gram99_left : Option (Grid 12) := box26397_13_gram99_leftRows.map Grid.ofRows
private theorem box26397_13_gram99_left_eq : splitChild? row26397Orientation.signs box26397_13_gram99_run0 0 0 4 7 (-95661427252296) false = box26397_13_gram99_left := by decide +kernel

private def box26397_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram99_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box26397_13_gram99_right : Option (Grid 12) := box26397_13_gram99_rightRows.map Grid.ofRows
private theorem box26397_13_gram99_right_eq : splitChild? row26397Orientation.signs box26397_13_gram99_run0 0 0 4 7 (-95661427252296) true = box26397_13_gram99_right := by decide +kernel

private def box26397_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram99_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642))).map Grid.toRows)
private def box26397_13_gram100_run0 : Option (Grid 12) := box26397_13_gram100_run0Rows.map Grid.ofRows
private theorem box26397_13_gram100_run0_eq : (box26397_13_gram99_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642)) = box26397_13_gram100_run0 := by decide +kernel

private theorem box26397_13_gram100_run : box26397_13_gram99_left.bind (run row26397Orientation.signs 11 0x70627642704274207094906290429674927470627642) = box26397_13_gram100_run0 :=
  box26397_13_gram100_run0_eq

def box26397_13_gram100 : Tree 12 := .close 11 0x70627642704274207094906290429674927470627642
private theorem box26397_13_gram100_checked : box26397_13_gram100.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram100_run (by decide +kernel)

private def box26397_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram99_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274))).map Grid.toRows)
private def box26397_13_gram101_run0 : Option (Grid 12) := box26397_13_gram101_run0Rows.map Grid.ofRows
private theorem box26397_13_gram101_run0_eq : (box26397_13_gram99_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274)) = box26397_13_gram101_run0 := by decide +kernel

private theorem box26397_13_gram101_run : box26397_13_gram99_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274) = box26397_13_gram101_run0 :=
  box26397_13_gram101_run0_eq

def box26397_13_gram101 : Tree 12 := .close 8 0x31202143324032909062904296749274
private theorem box26397_13_gram101_checked : box26397_13_gram101.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram101_run (by decide +kernel)

def box26397_13_gram99 : Tree 12 := .split 4 0x3210216076426042 4 7 (-95661427252296) box26397_13_gram100 box26397_13_gram101
private theorem box26397_13_gram99_checked : box26397_13_gram99.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram99_run box26397_13_gram99_left_eq box26397_13_gram99_right_eq box26397_13_gram100_checked box26397_13_gram101_checked

def box26397_13_gram89 : Tree 12 := .split 0 0x0 2 4 (-66640561284904) box26397_13_gram90 box26397_13_gram99
private theorem box26397_13_gram89_checked : box26397_13_gram89.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram89_run box26397_13_gram89_left_eq box26397_13_gram89_right_eq box26397_13_gram90_checked box26397_13_gram99_checked

private theorem box26397_13_gram102_run : box26397_13_gram88_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram88_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram88_right

private def box26397_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram88_right 0 0 2 4 (-66640561284904) false).map Grid.toRows)
private def box26397_13_gram102_left : Option (Grid 12) := box26397_13_gram102_leftRows.map Grid.ofRows
private theorem box26397_13_gram102_left_eq : splitChild? row26397Orientation.signs box26397_13_gram88_right 0 0 2 4 (-66640561284904) false = box26397_13_gram102_left := by decide +kernel

private def box26397_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram88_right 0 0 2 4 (-66640561284904) true).map Grid.toRows)
private def box26397_13_gram102_right : Option (Grid 12) := box26397_13_gram102_rightRows.map Grid.ofRows
private theorem box26397_13_gram102_right_eq : splitChild? row26397Orientation.signs box26397_13_gram88_right 0 0 2 4 (-66640561284904) true = box26397_13_gram102_right := by decide +kernel

private theorem box26397_13_gram103_run : box26397_13_gram102_left.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram102_left :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram102_left

private def box26397_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram102_left 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box26397_13_gram103_left : Option (Grid 12) := box26397_13_gram103_leftRows.map Grid.ofRows
private theorem box26397_13_gram103_left_eq : splitChild? row26397Orientation.signs box26397_13_gram102_left 0 0 4 7 (-50342003818984) false = box26397_13_gram103_left := by decide +kernel

private def box26397_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram102_left 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box26397_13_gram103_right : Option (Grid 12) := box26397_13_gram103_rightRows.map Grid.ofRows
private theorem box26397_13_gram103_right_eq : splitChild? row26397Orientation.signs box26397_13_gram102_left 0 0 4 7 (-50342003818984) true = box26397_13_gram103_right := by decide +kernel

private def box26397_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram103_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_13_gram104_run0 : Option (Grid 12) := box26397_13_gram104_run0Rows.map Grid.ofRows
private theorem box26397_13_gram104_run0_eq : (box26397_13_gram103_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_13_gram104_run0 := by decide +kernel

private theorem box26397_13_gram104_run : box26397_13_gram103_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_13_gram104_run0 :=
  box26397_13_gram104_run0_eq

private def box26397_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram104_run0 0 0 2 4 (-86119695876192) false).map Grid.toRows)
private def box26397_13_gram104_left : Option (Grid 12) := box26397_13_gram104_leftRows.map Grid.ofRows
private theorem box26397_13_gram104_left_eq : splitChild? row26397Orientation.signs box26397_13_gram104_run0 0 0 2 4 (-86119695876192) false = box26397_13_gram104_left := by decide +kernel

private def box26397_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram104_run0 0 0 2 4 (-86119695876192) true).map Grid.toRows)
private def box26397_13_gram104_right : Option (Grid 12) := box26397_13_gram104_rightRows.map Grid.ofRows
private theorem box26397_13_gram104_right_eq : splitChild? row26397Orientation.signs box26397_13_gram104_run0 0 0 2 4 (-86119695876192) true = box26397_13_gram104_right := by decide +kernel

private theorem box26397_13_gram105_run : box26397_13_gram104_left.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram104_left :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram104_left

private def box26397_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram104_left 0 0 4 7 (-61671859677312) false).map Grid.toRows)
private def box26397_13_gram105_left : Option (Grid 12) := box26397_13_gram105_leftRows.map Grid.ofRows
private theorem box26397_13_gram105_left_eq : splitChild? row26397Orientation.signs box26397_13_gram104_left 0 0 4 7 (-61671859677312) false = box26397_13_gram105_left := by decide +kernel

private def box26397_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram104_left 0 0 4 7 (-61671859677312) true).map Grid.toRows)
private def box26397_13_gram105_right : Option (Grid 12) := box26397_13_gram105_rightRows.map Grid.ofRows
private theorem box26397_13_gram105_right_eq : splitChild? row26397Orientation.signs box26397_13_gram104_left 0 0 4 7 (-61671859677312) true = box26397_13_gram105_right := by decide +kernel

private def box26397_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram105_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_13_gram106_run0 : Option (Grid 12) := box26397_13_gram106_run0Rows.map Grid.ofRows
private theorem box26397_13_gram106_run0_eq : (box26397_13_gram105_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_13_gram106_run0 := by decide +kernel

private theorem box26397_13_gram106_run : box26397_13_gram105_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_13_gram106_run0 :=
  box26397_13_gram106_run0_eq

private def box26397_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram106_run0 0 0 2 4 (-95859263171836) false).map Grid.toRows)
private def box26397_13_gram106_left : Option (Grid 12) := box26397_13_gram106_leftRows.map Grid.ofRows
private theorem box26397_13_gram106_left_eq : splitChild? row26397Orientation.signs box26397_13_gram106_run0 0 0 2 4 (-95859263171836) false = box26397_13_gram106_left := by decide +kernel

private def box26397_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram106_run0 0 0 2 4 (-95859263171836) true).map Grid.toRows)
private def box26397_13_gram106_right : Option (Grid 12) := box26397_13_gram106_rightRows.map Grid.ofRows
private theorem box26397_13_gram106_right_eq : splitChild? row26397Orientation.signs box26397_13_gram106_run0 0 0 2 4 (-95859263171836) true = box26397_13_gram106_right := by decide +kernel

private def box26397_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram106_left.bind (run row26397Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26397_13_gram107_run0 : Option (Grid 12) := box26397_13_gram107_run0Rows.map Grid.ofRows
private theorem box26397_13_gram107_run0_eq : (box26397_13_gram106_left.bind (run row26397Orientation.signs 3 0x907290427042)) = box26397_13_gram107_run0 := by decide +kernel

private theorem box26397_13_gram107_run : box26397_13_gram106_left.bind (run row26397Orientation.signs 3 0x907290427042) = box26397_13_gram107_run0 :=
  box26397_13_gram107_run0_eq

def box26397_13_gram107 : Tree 12 := .close 3 0x907290427042
private theorem box26397_13_gram107_checked : box26397_13_gram107.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram107_run (by decide +kernel)

private def box26397_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram106_right.bind (run row26397Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26397_13_gram108_run0 : Option (Grid 12) := box26397_13_gram108_run0Rows.map Grid.ofRows
private theorem box26397_13_gram108_run0_eq : (box26397_13_gram106_right.bind (run row26397Orientation.signs 3 0x907290427042)) = box26397_13_gram108_run0 := by decide +kernel

private theorem box26397_13_gram108_run : box26397_13_gram106_right.bind (run row26397Orientation.signs 3 0x907290427042) = box26397_13_gram108_run0 :=
  box26397_13_gram108_run0_eq

def box26397_13_gram108 : Tree 12 := .close 3 0x907290427042
private theorem box26397_13_gram108_checked : box26397_13_gram108.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram108_run (by decide +kernel)

def box26397_13_gram106 : Tree 12 := .split 1 0x9274 2 4 (-95859263171836) box26397_13_gram107 box26397_13_gram108
private theorem box26397_13_gram106_checked : box26397_13_gram106.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram106_run box26397_13_gram106_left_eq box26397_13_gram106_right_eq box26397_13_gram107_checked box26397_13_gram108_checked

private def box26397_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram105_right.bind (run row26397Orientation.signs 25 0xb054b0935093b963b9535491539195416370b3409340734091409130b476b076709460949674b07490746074907276427042))).map Grid.toRows)
private def box26397_13_gram109_run0 : Option (Grid 12) := box26397_13_gram109_run0Rows.map Grid.ofRows
private theorem box26397_13_gram109_run0_eq : (box26397_13_gram105_right.bind (run row26397Orientation.signs 25 0xb054b0935093b963b9535491539195416370b3409340734091409130b476b076709460949674b07490746074907276427042)) = box26397_13_gram109_run0 := by decide +kernel

private theorem box26397_13_gram109_run : box26397_13_gram105_right.bind (run row26397Orientation.signs 25 0xb054b0935093b963b9535491539195416370b3409340734091409130b476b076709460949674b07490746074907276427042) = box26397_13_gram109_run0 :=
  box26397_13_gram109_run0_eq

def box26397_13_gram109 : Tree 12 := .close 25 0xb054b0935093b963b9535491539195416370b3409340734091409130b476b076709460949674b07490746074907276427042
private theorem box26397_13_gram109_checked : box26397_13_gram109.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram109_run (by decide +kernel)

def box26397_13_gram105 : Tree 12 := .split 0 0x0 4 7 (-61671859677312) box26397_13_gram106 box26397_13_gram109
private theorem box26397_13_gram105_checked : box26397_13_gram105.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram105_run box26397_13_gram105_left_eq box26397_13_gram105_right_eq box26397_13_gram106_checked box26397_13_gram109_checked

private def box26397_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram104_right.bind (run row26397Orientation.signs 3 0x709490727042))).map Grid.toRows)
private def box26397_13_gram110_run0 : Option (Grid 12) := box26397_13_gram110_run0Rows.map Grid.ofRows
private theorem box26397_13_gram110_run0_eq : (box26397_13_gram104_right.bind (run row26397Orientation.signs 3 0x709490727042)) = box26397_13_gram110_run0 := by decide +kernel

private theorem box26397_13_gram110_run : box26397_13_gram104_right.bind (run row26397Orientation.signs 3 0x709490727042) = box26397_13_gram110_run0 :=
  box26397_13_gram110_run0_eq

def box26397_13_gram110 : Tree 12 := .close 3 0x709490727042
private theorem box26397_13_gram110_checked : box26397_13_gram110.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram110_run (by decide +kernel)

def box26397_13_gram104 : Tree 12 := .split 1 0x9274 2 4 (-86119695876192) box26397_13_gram105 box26397_13_gram110
private theorem box26397_13_gram104_checked : box26397_13_gram104.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram104_run box26397_13_gram104_left_eq box26397_13_gram104_right_eq box26397_13_gram105_checked box26397_13_gram110_checked

private theorem box26397_13_gram111_run : box26397_13_gram103_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram103_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram103_right

private def box26397_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram103_right 0 0 2 4 (-86119695876192) false).map Grid.toRows)
private def box26397_13_gram111_left : Option (Grid 12) := box26397_13_gram111_leftRows.map Grid.ofRows
private theorem box26397_13_gram111_left_eq : splitChild? row26397Orientation.signs box26397_13_gram103_right 0 0 2 4 (-86119695876192) false = box26397_13_gram111_left := by decide +kernel

private def box26397_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram103_right 0 0 2 4 (-86119695876192) true).map Grid.toRows)
private def box26397_13_gram111_right : Option (Grid 12) := box26397_13_gram111_rightRows.map Grid.ofRows
private theorem box26397_13_gram111_right_eq : splitChild? row26397Orientation.signs box26397_13_gram103_right 0 0 2 4 (-86119695876192) true = box26397_13_gram111_right := by decide +kernel

private def box26397_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram111_left.bind (run row26397Orientation.signs 32 0xba7575b475b3ba737563ba5365b1b78154717341b34075a971b8b187b476b1746174b074a793b0437531762173406340714071307320b476607476427142704260423240))).map Grid.toRows)
private def box26397_13_gram112_run0 : Option (Grid 12) := box26397_13_gram112_run0Rows.map Grid.ofRows
private theorem box26397_13_gram112_run0_eq : (box26397_13_gram111_left.bind (run row26397Orientation.signs 32 0xba7575b475b3ba737563ba5365b1b78154717341b34075a971b8b187b476b1746174b074a793b0437531762173406340714071307320b476607476427142704260423240)) = box26397_13_gram112_run0 := by decide +kernel

private def box26397_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram112_run0.bind (run row26397Orientation.signs 2 0xba7575b4))).map Grid.toRows)
private def box26397_13_gram112_run32 : Option (Grid 12) := box26397_13_gram112_run32Rows.map Grid.ofRows
private theorem box26397_13_gram112_run32_eq : (box26397_13_gram112_run0.bind (run row26397Orientation.signs 2 0xba7575b4)) = box26397_13_gram112_run32 := by decide +kernel

private theorem box26397_13_gram112_run : box26397_13_gram111_left.bind (run row26397Orientation.signs 34 0xba7575b475b3ba737563ba5365b1b78154717341b34075a971b8b187b476b1746174b074a793b0437531762173406340714071307320b476607476427142704260423240) = box26397_13_gram112_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0xba7575b475b3ba737563ba5365b1b78154717341b34075a971b8b187b476b1746174b074a793b0437531762173406340714071307320b476607476427142704260423240 box26397_13_gram112_run0_eq (box26397_13_gram112_run32_eq)

def box26397_13_gram112 : Tree 12 := .close 34 0xba7575b475b3ba737563ba5365b1b78154717341b34075a971b8b187b476b1746174b074a793b0437531762173406340714071307320b476607476427142704260423240
private theorem box26397_13_gram112_checked : box26397_13_gram112.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram112_run (by decide +kernel)

private def box26397_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram111_right.bind (run row26397Orientation.signs 32 0x21b5b274b17452a3a293a273b26192415231a7403240214061203210a487a287b187a087b476a78452749174217480736042b47184715471827175313270734071407130607276427042))).map Grid.toRows)
private def box26397_13_gram113_run0 : Option (Grid 12) := box26397_13_gram113_run0Rows.map Grid.ofRows
private theorem box26397_13_gram113_run0_eq : (box26397_13_gram111_right.bind (run row26397Orientation.signs 32 0x21b5b274b17452a3a293a273b26192415231a7403240214061203210a487a287b187a087b476a78452749174217480736042b47184715471827175313270734071407130607276427042)) = box26397_13_gram113_run0 := by decide +kernel

private def box26397_13_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram113_run0.bind (run row26397Orientation.signs 5 0x21b5b274b17452a3a293))).map Grid.toRows)
private def box26397_13_gram113_run32 : Option (Grid 12) := box26397_13_gram113_run32Rows.map Grid.ofRows
private theorem box26397_13_gram113_run32_eq : (box26397_13_gram113_run0.bind (run row26397Orientation.signs 5 0x21b5b274b17452a3a293)) = box26397_13_gram113_run32 := by decide +kernel

private theorem box26397_13_gram113_run : box26397_13_gram111_right.bind (run row26397Orientation.signs 37 0x21b5b274b17452a3a293a273b26192415231a7403240214061203210a487a287b187a087b476a78452749174217480736042b47184715471827175313270734071407130607276427042) = box26397_13_gram113_run32 :=
  run_from_eq row26397Orientation.signs 32 5 0x21b5b274b17452a3a293a273b26192415231a7403240214061203210a487a287b187a087b476a78452749174217480736042b47184715471827175313270734071407130607276427042 box26397_13_gram113_run0_eq (box26397_13_gram113_run32_eq)

def box26397_13_gram113 : Tree 12 := .close 37 0x21b5b274b17452a3a293a273b26192415231a7403240214061203210a487a287b187a087b476a78452749174217480736042b47184715471827175313270734071407130607276427042
private theorem box26397_13_gram113_checked : box26397_13_gram113.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram113_run (by decide +kernel)

def box26397_13_gram111 : Tree 12 := .split 0 0x0 2 4 (-86119695876192) box26397_13_gram112 box26397_13_gram113
private theorem box26397_13_gram111_checked : box26397_13_gram111.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram111_run box26397_13_gram111_left_eq box26397_13_gram111_right_eq box26397_13_gram112_checked box26397_13_gram113_checked

def box26397_13_gram103 : Tree 12 := .split 0 0x0 4 7 (-50342003818984) box26397_13_gram104 box26397_13_gram111
private theorem box26397_13_gram103_checked : box26397_13_gram103.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram103_run box26397_13_gram103_left_eq box26397_13_gram103_right_eq box26397_13_gram104_checked box26397_13_gram111_checked

private def box26397_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram102_right.bind (run row26397Orientation.signs 24 0xa097a087a04390729241a470a7402140a087a784917421748073a4538471547173417041753173407140712092747042))).map Grid.toRows)
private def box26397_13_gram114_run0 : Option (Grid 12) := box26397_13_gram114_run0Rows.map Grid.ofRows
private theorem box26397_13_gram114_run0_eq : (box26397_13_gram102_right.bind (run row26397Orientation.signs 24 0xa097a087a04390729241a470a7402140a087a784917421748073a4538471547173417041753173407140712092747042)) = box26397_13_gram114_run0 := by decide +kernel

private theorem box26397_13_gram114_run : box26397_13_gram102_right.bind (run row26397Orientation.signs 24 0xa097a087a04390729241a470a7402140a087a784917421748073a4538471547173417041753173407140712092747042) = box26397_13_gram114_run0 :=
  box26397_13_gram114_run0_eq

def box26397_13_gram114 : Tree 12 := .close 24 0xa097a087a04390729241a470a7402140a087a784917421748073a4538471547173417041753173407140712092747042
private theorem box26397_13_gram114_checked : box26397_13_gram114.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram114_run (by decide +kernel)

def box26397_13_gram102 : Tree 12 := .split 0 0x0 2 4 (-66640561284904) box26397_13_gram103 box26397_13_gram114
private theorem box26397_13_gram102_checked : box26397_13_gram102.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram102_run box26397_13_gram102_left_eq box26397_13_gram102_right_eq box26397_13_gram103_checked box26397_13_gram114_checked

def box26397_13_gram88 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box26397_13_gram89 box26397_13_gram102
theorem box26397_13_gram88_checked : box26397_13_gram88.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram88_run box26397_13_gram88_left_eq box26397_13_gram88_right_eq box26397_13_gram89_checked box26397_13_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
