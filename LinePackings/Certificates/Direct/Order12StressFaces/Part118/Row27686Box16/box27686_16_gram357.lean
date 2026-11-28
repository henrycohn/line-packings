module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram356_left.bind (run row27686Orientation.signs 5 0x217350312130537175a1))).map Grid.toRows)
private def box27686_16_gram357_run0 : Option (Grid 12) := box27686_16_gram357_run0Rows.map Grid.ofRows
private theorem box27686_16_gram357_run0_eq : (box27686_16_gram356_left.bind (run row27686Orientation.signs 5 0x217350312130537175a1)) = box27686_16_gram357_run0 := by decide +kernel

private theorem box27686_16_gram357_run : box27686_16_gram356_left.bind (run row27686Orientation.signs 5 0x217350312130537175a1) = box27686_16_gram357_run0 :=
  box27686_16_gram357_run0_eq

private def box27686_16_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram357_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram357_left : Option (Grid 12) := box27686_16_gram357_leftRows.map Grid.ofRows
private theorem box27686_16_gram357_left_eq : splitChild? row27686Orientation.signs box27686_16_gram357_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram357_left := by decide +kernel

private def box27686_16_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram357_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram357_right : Option (Grid 12) := box27686_16_gram357_rightRows.map Grid.ofRows
private theorem box27686_16_gram357_right_eq : splitChild? row27686Orientation.signs box27686_16_gram357_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram357_right := by decide +kernel

private def box27686_16_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram357_left.bind (run row27686Orientation.signs 17 0x217321303210217321306320321060525273217350312130321075a3217353713210))).map Grid.toRows)
private def box27686_16_gram358_run0 : Option (Grid 12) := box27686_16_gram358_run0Rows.map Grid.ofRows
private theorem box27686_16_gram358_run0_eq : (box27686_16_gram357_left.bind (run row27686Orientation.signs 17 0x217321303210217321306320321060525273217350312130321075a3217353713210)) = box27686_16_gram358_run0 := by decide +kernel

private theorem box27686_16_gram358_run : box27686_16_gram357_left.bind (run row27686Orientation.signs 17 0x217321303210217321306320321060525273217350312130321075a3217353713210) = box27686_16_gram358_run0 :=
  box27686_16_gram358_run0_eq

private def box27686_16_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram358_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram358_left : Option (Grid 12) := box27686_16_gram358_leftRows.map Grid.ofRows
private theorem box27686_16_gram358_left_eq : splitChild? row27686Orientation.signs box27686_16_gram358_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram358_left := by decide +kernel

private def box27686_16_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram358_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram358_right : Option (Grid 12) := box27686_16_gram358_rightRows.map Grid.ofRows
private theorem box27686_16_gram358_right_eq : splitChild? row27686Orientation.signs box27686_16_gram358_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram358_right := by decide +kernel

private def box27686_16_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram358_left.bind (run row27686Orientation.signs 32 0x6052763263712130321052732173a653635276328741213032108493527321736352987197315031a94097409140213032105273217390435371a0415041973140312130321087a375a32173a073914375a1a471a3714371703121303210))).map Grid.toRows)
private def box27686_16_gram359_run0 : Option (Grid 12) := box27686_16_gram359_run0Rows.map Grid.ofRows
private theorem box27686_16_gram359_run0_eq : (box27686_16_gram358_left.bind (run row27686Orientation.signs 32 0x6052763263712130321052732173a653635276328741213032108493527321736352987197315031a94097409140213032105273217390435371a0415041973140312130321087a375a32173a073914375a1a471a3714371703121303210)) = box27686_16_gram359_run0 := by decide +kernel

private def box27686_16_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram359_run0.bind (run row27686Orientation.signs 15 0x6052763263712130321052732173a6536352763287412130321084935273))).map Grid.toRows)
private def box27686_16_gram359_run32 : Option (Grid 12) := box27686_16_gram359_run32Rows.map Grid.ofRows
private theorem box27686_16_gram359_run32_eq : (box27686_16_gram359_run0.bind (run row27686Orientation.signs 15 0x6052763263712130321052732173a6536352763287412130321084935273)) = box27686_16_gram359_run32 := by decide +kernel

private theorem box27686_16_gram359_run : box27686_16_gram358_left.bind (run row27686Orientation.signs 47 0x6052763263712130321052732173a653635276328741213032108493527321736352987197315031a94097409140213032105273217390435371a0415041973140312130321087a375a32173a073914375a1a471a3714371703121303210) = box27686_16_gram359_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6052763263712130321052732173a653635276328741213032108493527321736352987197315031a94097409140213032105273217390435371a0415041973140312130321087a375a32173a073914375a1a471a3714371703121303210 box27686_16_gram359_run0_eq (box27686_16_gram359_run32_eq)

private def box27686_16_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram359_run32 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram359_left : Option (Grid 12) := box27686_16_gram359_leftRows.map Grid.ofRows
private theorem box27686_16_gram359_left_eq : splitChild? row27686Orientation.signs box27686_16_gram359_run32 0 0 1 10 (126123127244601) false = box27686_16_gram359_left := by decide +kernel

private def box27686_16_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram359_run32 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram359_right : Option (Grid 12) := box27686_16_gram359_rightRows.map Grid.ofRows
private theorem box27686_16_gram359_right_eq : splitChild? row27686Orientation.signs box27686_16_gram359_run32 0 0 1 10 (126123127244601) true = box27686_16_gram359_right := by decide +kernel

private def box27686_16_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram359_left.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a693a9839873957385739672635285715371a341a940a67597a387a392a3a983a273527375a1a471a371a041))).map Grid.toRows)
private def box27686_16_gram360_run0 : Option (Grid 12) := box27686_16_gram360_run0Rows.map Grid.ofRows
private theorem box27686_16_gram360_run0_eq : (box27686_16_gram359_left.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a693a9839873957385739672635285715371a341a940a67597a387a392a3a983a273527375a1a471a371a041)) = box27686_16_gram360_run0 := by decide +kernel

private theorem box27686_16_gram360_run : box27686_16_gram359_left.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a693a9839873957385739672635285715371a341a940a67597a387a392a3a983a273527375a1a471a371a041) = box27686_16_gram360_run0 :=
  box27686_16_gram360_run0_eq

def box27686_16_gram360 : Tree 12 := .close 28 0x98b696a586a598a395a385a3a693a9839873957385739672635285715371a341a940a67597a387a392a3a983a273527375a1a471a371a041
private theorem box27686_16_gram360_checked : box27686_16_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram359_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram360_run (by decide +kernel)

private def box27686_16_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram359_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3987382735273a6536352763253718621a940961086b961a587a375a3a9839873a2738273a65363526052a341a0415041961061a587a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram361_run0 : Option (Grid 12) := box27686_16_gram361_run0Rows.map Grid.ofRows
private theorem box27686_16_gram361_run0_eq : (box27686_16_gram359_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3987382735273a6536352763253718621a940961086b961a587a375a3a9839873a2738273a65363526052a341a0415041961061a587a3527375a154a1a471a371)) = box27686_16_gram361_run0 := by decide +kernel

private def box27686_16_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram361_run0.bind (run row27686Orientation.signs 15 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3))).map Grid.toRows)
private def box27686_16_gram361_run32 : Option (Grid 12) := box27686_16_gram361_run32Rows.map Grid.ofRows
private theorem box27686_16_gram361_run32_eq : (box27686_16_gram361_run0.bind (run row27686Orientation.signs 15 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3)) = box27686_16_gram361_run32 := by decide +kernel

private theorem box27686_16_gram361_run : box27686_16_gram359_right.bind (run row27686Orientation.signs 47 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3987382735273a6536352763253718621a940961086b961a587a375a3a9839873a2738273a65363526052a341a0415041961061a587a3527375a154a1a471a371) = box27686_16_gram361_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3987382735273a6536352763253718621a940961086b961a587a375a3a9839873a2738273a65363526052a341a0415041961061a587a3527375a154a1a471a371 box27686_16_gram361_run0_eq (box27686_16_gram361_run32_eq)

def box27686_16_gram361 : Tree 12 := .close 47 0x63a996b863b8b39898b6a6759673769263526371862186b996b861a592a3987382735273a6536352763253718621a940961086b961a587a375a3a9839873a2738273a65363526052a341a0415041961061a587a3527375a154a1a471a371
private theorem box27686_16_gram361_checked : box27686_16_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram361_run (by decide +kernel)

def box27686_16_gram359 : Tree 12 := .split 47 0x6052763263712130321052732173a653635276328741213032108493527321736352987197315031a94097409140213032105273217390435371a0415041973140312130321087a375a32173a073914375a1a471a3714371703121303210 1 10 (126123127244601) box27686_16_gram360 box27686_16_gram361
private theorem box27686_16_gram359_checked : box27686_16_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram358_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram359_run box27686_16_gram359_left_eq box27686_16_gram359_right_eq box27686_16_gram360_checked box27686_16_gram361_checked

private def box27686_16_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram358_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273527321738073a6537653904363527032809184715371983140312130321087a375a384935273217398539543914375a15471a371637153714371703121303210))).map Grid.toRows)
private def box27686_16_gram362_run0 : Option (Grid 12) := box27686_16_gram362_run0Rows.map Grid.ofRows
private theorem box27686_16_gram362_run0_eq : (box27686_16_gram358_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273527321738073a6537653904363527032809184715371983140312130321087a375a384935273217398539543914375a15471a371637153714371703121303210)) = box27686_16_gram362_run0 := by decide +kernel

private def box27686_16_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram362_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273))).map Grid.toRows)
private def box27686_16_gram362_run32 : Option (Grid 12) := box27686_16_gram362_run32Rows.map Grid.ofRows
private theorem box27686_16_gram362_run32_eq : (box27686_16_gram362_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273)) = box27686_16_gram362_run32 := by decide +kernel

private def box27686_16_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram362_run32.bind (run row27686Orientation.signs 13 0x63b8b39898b69873967363727632862176216321974021303210))).map Grid.toRows)
private def box27686_16_gram362_run64 : Option (Grid 12) := box27686_16_gram362_run64Rows.map Grid.ofRows
private theorem box27686_16_gram362_run64_eq : (box27686_16_gram362_run32.bind (run row27686Orientation.signs 13 0x63b8b39898b69873967363727632862176216321974021303210)) = box27686_16_gram362_run64 := by decide +kernel

private theorem box27686_16_gram362_run : box27686_16_gram358_right.bind (run row27686Orientation.signs 77 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273527321738073a6537653904363527032809184715371983140312130321087a375a384935273217398539543914375a15471a371637153714371703121303210) = box27686_16_gram362_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273527321738073a6537653904363527032809184715371983140312130321087a375a384935273217398539543914375a15471a371637153714371703121303210 box27686_16_gram362_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273 box27686_16_gram362_run32_eq (box27686_16_gram362_run64_eq))

def box27686_16_gram362 : Tree 12 := .close 77 0x63b8b39898b6987396736372763286217621632197402130321086b961a59873827321737632703298718741a6216321974021309610321061a58493a273217360529741504197315031a621984091402130321061a58493a273527321738073a6537653904363527032809184715371983140312130321087a375a384935273217398539543914375a15471a371637153714371703121303210
private theorem box27686_16_gram362_checked : box27686_16_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram358_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram362_run (by decide +kernel)

def box27686_16_gram358 : Tree 12 := .split 17 0x217321303210217321306320321060525273217350312130321075a3217353713210 1 7 (-79948863757265) box27686_16_gram359 box27686_16_gram362
private theorem box27686_16_gram358_checked : box27686_16_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram358_run box27686_16_gram358_left_eq box27686_16_gram358_right_eq box27686_16_gram359_checked box27686_16_gram362_checked

private def box27686_16_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram357_right.bind (run row27686Orientation.signs 6 0x527332102173213032102173))).map Grid.toRows)
private def box27686_16_gram363_run0 : Option (Grid 12) := box27686_16_gram363_run0Rows.map Grid.ofRows
private theorem box27686_16_gram363_run0_eq : (box27686_16_gram357_right.bind (run row27686Orientation.signs 6 0x527332102173213032102173)) = box27686_16_gram363_run0 := by decide +kernel

private theorem box27686_16_gram363_run : box27686_16_gram357_right.bind (run row27686Orientation.signs 6 0x527332102173213032102173) = box27686_16_gram363_run0 :=
  box27686_16_gram363_run0_eq

private def box27686_16_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram363_run0 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram363_left : Option (Grid 12) := box27686_16_gram363_leftRows.map Grid.ofRows
private theorem box27686_16_gram363_left_eq : splitChild? row27686Orientation.signs box27686_16_gram363_run0 0 0 1 7 (-79948863757265) false = box27686_16_gram363_left := by decide +kernel

private def box27686_16_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram363_run0 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram363_right : Option (Grid 12) := box27686_16_gram363_rightRows.map Grid.ofRows
private theorem box27686_16_gram363_right_eq : splitChild? row27686Orientation.signs box27686_16_gram363_run0 0 0 1 7 (-79948863757265) true = box27686_16_gram363_right := by decide +kernel

private def box27686_16_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram363_left.bind (run row27686Orientation.signs 32 0x2130321021732130321084932173809197415031a940914021303210217380738471537198318431403121306320321087a375a32173a07391436052a471a371437170312130))).map Grid.toRows)
private def box27686_16_gram364_run0 : Option (Grid 12) := box27686_16_gram364_run0Rows.map Grid.ofRows
private theorem box27686_16_gram364_run0_eq : (box27686_16_gram363_left.bind (run row27686Orientation.signs 32 0x2130321021732130321084932173809197415031a940914021303210217380738471537198318431403121306320321087a375a32173a07391436052a471a371437170312130)) = box27686_16_gram364_run0 := by decide +kernel

private def box27686_16_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram364_run0.bind (run row27686Orientation.signs 3 0x213032102173))).map Grid.toRows)
private def box27686_16_gram364_run32 : Option (Grid 12) := box27686_16_gram364_run32Rows.map Grid.ofRows
private theorem box27686_16_gram364_run32_eq : (box27686_16_gram364_run0.bind (run row27686Orientation.signs 3 0x213032102173)) = box27686_16_gram364_run32 := by decide +kernel

private theorem box27686_16_gram364_run : box27686_16_gram363_left.bind (run row27686Orientation.signs 35 0x2130321021732130321084932173809197415031a940914021303210217380738471537198318431403121306320321087a375a32173a07391436052a471a371437170312130) = box27686_16_gram364_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x2130321021732130321084932173809197415031a940914021303210217380738471537198318431403121306320321087a375a32173a07391436052a471a371437170312130 box27686_16_gram364_run0_eq (box27686_16_gram364_run32_eq)

private def box27686_16_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram364_run32 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram364_left : Option (Grid 12) := box27686_16_gram364_leftRows.map Grid.ofRows
private theorem box27686_16_gram364_left_eq : splitChild? row27686Orientation.signs box27686_16_gram364_run32 0 0 1 10 (126123127244601) false = box27686_16_gram364_left := by decide +kernel

private def box27686_16_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram364_run32 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram364_right : Option (Grid 12) := box27686_16_gram364_rightRows.map Grid.ofRows
private theorem box27686_16_gram364_right_eq : splitChild? row27686Orientation.signs box27686_16_gram364_run32 0 0 1 10 (126123127244601) true = box27686_16_gram364_right := by decide +kernel

private def box27686_16_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram364_left.bind (run row27686Orientation.signs 32 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a561a5917498a392a390a3a9839783987385738173a653635260528571547153718741a041a9409740a67587a390a38493a983a273527375a1a471a371a0419840))).map Grid.toRows)
private def box27686_16_gram365_run0 : Option (Grid 12) := box27686_16_gram365_run0Rows.map Grid.ofRows
private theorem box27686_16_gram365_run0_eq : (box27686_16_gram364_left.bind (run row27686Orientation.signs 32 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a561a5917498a392a390a3a9839783987385738173a653635260528571547153718741a041a9409740a67587a390a38493a983a273527375a1a471a371a0419840)) = box27686_16_gram365_run0 := by decide +kernel

private def box27686_16_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram365_run0.bind (run row27686Orientation.signs 15 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a5))).map Grid.toRows)
private def box27686_16_gram365_run32 : Option (Grid 12) := box27686_16_gram365_run32Rows.map Grid.ofRows
private theorem box27686_16_gram365_run32_eq : (box27686_16_gram365_run0.bind (run row27686Orientation.signs 15 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a5)) = box27686_16_gram365_run32 := by decide +kernel

private theorem box27686_16_gram365_run : box27686_16_gram364_left.bind (run row27686Orientation.signs 47 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a561a5917498a392a390a3a9839783987385738173a653635260528571547153718741a041a9409740a67587a390a38493a983a273527375a1a471a371a0419840) = box27686_16_gram365_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a561a5917498a392a390a3a9839783987385738173a653635260528571547153718741a041a9409740a67587a390a38493a983a273527375a1a471a371a0419840 box27686_16_gram365_run0_eq (box27686_16_gram365_run32_eq)

def box27686_16_gram365 : Tree 12 := .close 47 0xa9659574a69397839673a653769287a1a940961063b996b895b8b39886a561a5917498a392a390a3a9839783987385738173a653635260528571547153718741a041a9409740a67587a390a38493a983a273527375a1a471a371a0419840
private theorem box27686_16_gram365_checked : box27686_16_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram365_run (by decide +kernel)

private def box27686_16_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram364_right.bind (run row27686Orientation.signs 24 0x961061a590a3a9839873a653635260528741a04150419840974097a387a390a38493a983527375a1a471a371a0419840))).map Grid.toRows)
private def box27686_16_gram366_run0 : Option (Grid 12) := box27686_16_gram366_run0Rows.map Grid.ofRows
private theorem box27686_16_gram366_run0_eq : (box27686_16_gram364_right.bind (run row27686Orientation.signs 24 0x961061a590a3a9839873a653635260528741a04150419840974097a387a390a38493a983527375a1a471a371a0419840)) = box27686_16_gram366_run0 := by decide +kernel

private theorem box27686_16_gram366_run : box27686_16_gram364_right.bind (run row27686Orientation.signs 24 0x961061a590a3a9839873a653635260528741a04150419840974097a387a390a38493a983527375a1a471a371a0419840) = box27686_16_gram366_run0 :=
  box27686_16_gram366_run0_eq

private def box27686_16_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram366_run0 0 0 3 7 (-13914979958023) false).map Grid.toRows)
private def box27686_16_gram366_left : Option (Grid 12) := box27686_16_gram366_leftRows.map Grid.ofRows
private theorem box27686_16_gram366_left_eq : splitChild? row27686Orientation.signs box27686_16_gram366_run0 0 0 3 7 (-13914979958023) false = box27686_16_gram366_left := by decide +kernel

private def box27686_16_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram366_run0 0 0 3 7 (-13914979958023) true).map Grid.toRows)
private def box27686_16_gram366_right : Option (Grid 12) := box27686_16_gram366_rightRows.map Grid.ofRows
private theorem box27686_16_gram366_right_eq : splitChild? row27686Orientation.signs box27686_16_gram366_run0 0 0 3 7 (-13914979958023) true = box27686_16_gram366_right := by decide +kernel

private def box27686_16_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram366_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5a675a69398739573857363527632637153718741a94097409610321086b997a387a375a38493a983987352732173a07391436352a371537143717031))).map Grid.toRows)
private def box27686_16_gram367_run0 : Option (Grid 12) := box27686_16_gram367_run0Rows.map Grid.ofRows
private theorem box27686_16_gram367_run0_eq : (box27686_16_gram366_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5a675a69398739573857363527632637153718741a94097409610321086b997a387a375a38493a983987352732173a07391436352a371537143717031)) = box27686_16_gram367_run0 := by decide +kernel

private def box27686_16_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram367_run0.bind (run row27686Orientation.signs 3 0x63b8b39898b6))).map Grid.toRows)
private def box27686_16_gram367_run32 : Option (Grid 12) := box27686_16_gram367_run32Rows.map Grid.ofRows
private theorem box27686_16_gram367_run32_eq : (box27686_16_gram367_run0.bind (run row27686Orientation.signs 3 0x63b8b39898b6)) = box27686_16_gram367_run32 := by decide +kernel

private theorem box27686_16_gram367_run : box27686_16_gram366_left.bind (run row27686Orientation.signs 35 0x63b8b39898b696a586a5a675a69398739573857363527632637153718741a94097409610321086b997a387a375a38493a983987352732173a07391436352a371537143717031) = box27686_16_gram367_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b8b39898b696a586a5a675a69398739573857363527632637153718741a94097409610321086b997a387a375a38493a983987352732173a07391436352a371537143717031 box27686_16_gram367_run0_eq (box27686_16_gram367_run32_eq)

def box27686_16_gram367 : Tree 12 := .close 35 0x63b8b39898b696a586a5a675a69398739573857363527632637153718741a94097409610321086b997a387a375a38493a983987352732173a07391436352a371537143717031
private theorem box27686_16_gram367_checked : box27686_16_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram367_run (by decide +kernel)

private def box27686_16_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram366_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a586a5a675a693987395738573635276325371a94097409610321086b961a597a387a375a390a3a98352732173a073a653a37163717031))).map Grid.toRows)
private def box27686_16_gram368_run0 : Option (Grid 12) := box27686_16_gram368_run0Rows.map Grid.ofRows
private theorem box27686_16_gram368_run0_eq : (box27686_16_gram366_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a586a5a675a693987395738573635276325371a94097409610321086b961a597a387a375a390a3a98352732173a073a653a37163717031)) = box27686_16_gram368_run0 := by decide +kernel

private def box27686_16_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram368_run0.bind (run row27686Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27686_16_gram368_run32 : Option (Grid 12) := box27686_16_gram368_run32Rows.map Grid.ofRows
private theorem box27686_16_gram368_run32_eq : (box27686_16_gram368_run0.bind (run row27686Orientation.signs 1 0x63a9)) = box27686_16_gram368_run32 := by decide +kernel

private theorem box27686_16_gram368_run : box27686_16_gram366_right.bind (run row27686Orientation.signs 33 0x63a996b863b8b39898b696a586a5a675a693987395738573635276325371a94097409610321086b961a597a387a375a390a3a98352732173a073a653a37163717031) = box27686_16_gram368_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63a996b863b8b39898b696a586a5a675a693987395738573635276325371a94097409610321086b961a597a387a375a390a3a98352732173a073a653a37163717031 box27686_16_gram368_run0_eq (box27686_16_gram368_run32_eq)

def box27686_16_gram368 : Tree 12 := .close 33 0x63a996b863b8b39898b696a586a5a675a693987395738573635276325371a94097409610321086b961a597a387a375a390a3a98352732173a073a653a37163717031
private theorem box27686_16_gram368_checked : box27686_16_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram368_run (by decide +kernel)

def box27686_16_gram366 : Tree 12 := .split 24 0x961061a590a3a9839873a653635260528741a04150419840974097a387a390a38493a983527375a1a471a371a0419840 3 7 (-13914979958023) box27686_16_gram367 box27686_16_gram368
private theorem box27686_16_gram366_checked : box27686_16_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram366_run box27686_16_gram366_left_eq box27686_16_gram366_right_eq box27686_16_gram367_checked box27686_16_gram368_checked

def box27686_16_gram364 : Tree 12 := .split 35 0x2130321021732130321084932173809197415031a940914021303210217380738471537198318431403121306320321087a375a32173a07391436052a471a371437170312130 1 10 (126123127244601) box27686_16_gram365 box27686_16_gram366
private theorem box27686_16_gram364_checked : box27686_16_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram363_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram364_run box27686_16_gram364_left_eq box27686_16_gram364_right_eq box27686_16_gram365_checked box27686_16_gram366_checked

private def box27686_16_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram363_right.bind (run row27686Orientation.signs 32 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a273217380736152703280918471974197315031914021303210847353719831403121306320321087a375a3527321739143605287a175a1a471a3715371437170312130))).map Grid.toRows)
private def box27686_16_gram369_run0 : Option (Grid 12) := box27686_16_gram369_run0Rows.map Grid.ofRows
private theorem box27686_16_gram369_run0_eq : (box27686_16_gram363_right.bind (run row27686Orientation.signs 32 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a273217380736152703280918471974197315031914021303210847353719831403121306320321087a375a3527321739143605287a175a1a471a3715371437170312130)) = box27686_16_gram369_run0 := by decide +kernel

private def box27686_16_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram369_run0.bind (run row27686Orientation.signs 26 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a2732173))).map Grid.toRows)
private def box27686_16_gram369_run32 : Option (Grid 12) := box27686_16_gram369_run32Rows.map Grid.ofRows
private theorem box27686_16_gram369_run32_eq : (box27686_16_gram369_run0.bind (run row27686Orientation.signs 26 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a2732173)) = box27686_16_gram369_run32 := by decide +kernel

private theorem box27686_16_gram369_run : box27686_16_gram363_right.bind (run row27686Orientation.signs 58 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a273217380736152703280918471974197315031914021303210847353719831403121306320321087a375a3527321739143605287a175a1a471a3715371437170312130) = box27686_16_gram369_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a273217380736152703280918471974197315031914021303210847353719831403121306320321087a375a3527321739143605287a175a1a471a3715371437170312130 box27686_16_gram369_run0_eq (box27686_16_gram369_run32_eq)

private def box27686_16_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram369_run32 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram369_left : Option (Grid 12) := box27686_16_gram369_leftRows.map Grid.ofRows
private theorem box27686_16_gram369_left_eq : splitChild? row27686Orientation.signs box27686_16_gram369_run32 0 0 1 10 (126123127244601) false = box27686_16_gram369_left := by decide +kernel

private def box27686_16_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram369_run32 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram369_right : Option (Grid 12) := box27686_16_gram369_rightRows.map Grid.ofRows
private theorem box27686_16_gram369_right_eq : splitChild? row27686Orientation.signs box27686_16_gram369_run32 0 0 1 10 (126123127244601) true = box27686_16_gram369_right := by decide +kernel

private def box27686_16_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram369_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686a5a693a98398738573637263529671857153719741a6217621a9409840914061a597a387a375a390a380a3a983527376a275a1a471a371a621a940))).map Grid.toRows)
private def box27686_16_gram370_run0 : Option (Grid 12) := box27686_16_gram370_run0Rows.map Grid.ofRows
private theorem box27686_16_gram370_run0_eq : (box27686_16_gram369_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686a5a693a98398738573637263529671857153719741a6217621a9409840914061a597a387a375a390a380a3a983527376a275a1a471a371a621a940)) = box27686_16_gram370_run0 := by decide +kernel

private def box27686_16_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram370_run0.bind (run row27686Orientation.signs 3 0x63a996b863b8))).map Grid.toRows)
private def box27686_16_gram370_run32 : Option (Grid 12) := box27686_16_gram370_run32Rows.map Grid.ofRows
private theorem box27686_16_gram370_run32_eq : (box27686_16_gram370_run0.bind (run row27686Orientation.signs 3 0x63a996b863b8)) = box27686_16_gram370_run32 := by decide +kernel

private theorem box27686_16_gram370_run : box27686_16_gram369_left.bind (run row27686Orientation.signs 35 0x63a996b863b8b39898b686a5a693a98398738573637263529671857153719741a6217621a9409840914061a597a387a375a390a380a3a983527376a275a1a471a371a621a940) = box27686_16_gram370_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63a996b863b8b39898b686a5a693a98398738573637263529671857153719741a6217621a9409840914061a597a387a375a390a380a3a983527376a275a1a471a371a621a940 box27686_16_gram370_run0_eq (box27686_16_gram370_run32_eq)

def box27686_16_gram370 : Tree 12 := .close 35 0x63a996b863b8b39898b686a5a693a98398738573637263529671857153719741a6217621a9409840914061a597a387a375a390a380a3a983527376a275a1a471a371a621a940
private theorem box27686_16_gram370_checked : box27686_16_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram370_run (by decide +kernel)

private def box27686_16_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram369_right.bind (run row27686Orientation.signs 32 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372607263526052703296718471a051a04150417621a94098402130321061a587a3849352732173807376a2763287a175a154a1a471a371a041a621984021303210))).map Grid.toRows)
private def box27686_16_gram371_run0 : Option (Grid 12) := box27686_16_gram371_run0Rows.map Grid.ofRows
private theorem box27686_16_gram371_run0_eq : (box27686_16_gram369_right.bind (run row27686Orientation.signs 32 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372607263526052703296718471a051a04150417621a94098402130321061a587a3849352732173807376a2763287a175a154a1a471a371a041a621984021303210)) = box27686_16_gram371_run0 := by decide +kernel

private def box27686_16_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram371_run0.bind (run row27686Orientation.signs 32 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372))).map Grid.toRows)
private def box27686_16_gram371_run32 : Option (Grid 12) := box27686_16_gram371_run32Rows.map Grid.ofRows
private theorem box27686_16_gram371_run32_eq : (box27686_16_gram371_run0.bind (run row27686Orientation.signs 32 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372)) = box27686_16_gram371_run32 := by decide +kernel

private def box27686_16_gram371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram371_run32.bind (run row27686Orientation.signs 1 0x9061))).map Grid.toRows)
private def box27686_16_gram371_run64 : Option (Grid 12) := box27686_16_gram371_run64Rows.map Grid.ofRows
private theorem box27686_16_gram371_run64_eq : (box27686_16_gram371_run32.bind (run row27686Orientation.signs 1 0x9061)) = box27686_16_gram371_run64 := by decide +kernel

private theorem box27686_16_gram371_run : box27686_16_gram369_right.bind (run row27686Orientation.signs 65 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372607263526052703296718471a051a04150417621a94098402130321061a587a3849352732173807376a2763287a175a154a1a471a371a041a621984021303210) = box27686_16_gram371_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372607263526052703296718471a051a04150417621a94098402130321061a587a3849352732173807376a2763287a175a154a1a471a371a041a621984021303210 box27686_16_gram371_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372 box27686_16_gram371_run32_eq (box27686_16_gram371_run64_eq))

def box27686_16_gram371 : Tree 12 := .close 65 0x906190316021916096b898b661a56094a693a953956264a164718621762163216021a9409840961086b964a561a592a3a6938493a983a27382735273807395436372607263526052703296718471a051a04150417621a94098402130321061a587a3849352732173807376a2763287a175a154a1a471a371a041a621984021303210
private theorem box27686_16_gram371_checked : box27686_16_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram369_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram371_run (by decide +kernel)

def box27686_16_gram369 : Tree 12 := .split 58 0x61a5213032108493a2732173a073807363527032a62198402130321061a58493a27352732173a6219840213032108493a273217380736152703280918471974197315031914021303210847353719831403121306320321087a375a3527321739143605287a175a1a471a3715371437170312130 1 10 (126123127244601) box27686_16_gram370 box27686_16_gram371
private theorem box27686_16_gram369_checked : box27686_16_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram363_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram369_run box27686_16_gram369_left_eq box27686_16_gram369_right_eq box27686_16_gram370_checked box27686_16_gram371_checked

def box27686_16_gram363 : Tree 12 := .split 6 0x527332102173213032102173 1 7 (-79948863757265) box27686_16_gram364 box27686_16_gram369
private theorem box27686_16_gram363_checked : box27686_16_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram363_run box27686_16_gram363_left_eq box27686_16_gram363_right_eq box27686_16_gram364_checked box27686_16_gram369_checked

def box27686_16_gram357 : Tree 12 := .split 5 0x217350312130537175a1 3 7 (-19883711533846) box27686_16_gram358 box27686_16_gram363
theorem box27686_16_gram357_checked : box27686_16_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram356_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram357_run box27686_16_gram357_left_eq box27686_16_gram357_right_eq box27686_16_gram358_checked box27686_16_gram363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
