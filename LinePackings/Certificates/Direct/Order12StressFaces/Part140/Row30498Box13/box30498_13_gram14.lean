module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram13_left.bind (run row30498Orientation.signs 2 0xb05150a2))).map Grid.toRows)
private def box30498_13_gram14_run0 : Option (Grid 12) := box30498_13_gram14_run0Rows.map Grid.ofRows
private theorem box30498_13_gram14_run0_eq : (box30498_13_gram13_left.bind (run row30498Orientation.signs 2 0xb05150a2)) = box30498_13_gram14_run0 := by decide +kernel

private theorem box30498_13_gram14_run : box30498_13_gram13_left.bind (run row30498Orientation.signs 2 0xb05150a2) = box30498_13_gram14_run0 :=
  box30498_13_gram14_run0_eq

private def box30498_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram14_run0 0 0 2 10 (-82387224324217) false).map Grid.toRows)
private def box30498_13_gram14_left : Option (Grid 12) := box30498_13_gram14_leftRows.map Grid.ofRows
private theorem box30498_13_gram14_left_eq : splitChild? row30498Orientation.signs box30498_13_gram14_run0 0 0 2 10 (-82387224324217) false = box30498_13_gram14_left := by decide +kernel

private def box30498_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram14_run0 0 0 2 10 (-82387224324217) true).map Grid.toRows)
private def box30498_13_gram14_right : Option (Grid 12) := box30498_13_gram14_rightRows.map Grid.ofRows
private theorem box30498_13_gram14_right_eq : splitChild? row30498Orientation.signs box30498_13_gram14_run0 0 0 2 10 (-82387224324217) true = box30498_13_gram14_right := by decide +kernel

private def box30498_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram14_left.bind (run row30498Orientation.signs 32 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a270a2a0825471b76174a5547174a5547182a031607120807387a270a2a0826072b76287627562615282a0215050a863a787a582a576a275a265a250a2a382a072))).map Grid.toRows)
private def box30498_13_gram15_run0 : Option (Grid 12) := box30498_13_gram15_run0Rows.map Grid.ofRows
private theorem box30498_13_gram15_run0_eq : (box30498_13_gram14_left.bind (run row30498Orientation.signs 32 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a270a2a0825471b76174a5547174a5547182a031607120807387a270a2a0826072b76287627562615282a0215050a863a787a582a576a275a265a250a2a382a072)) = box30498_13_gram15_run0 := by decide +kernel

private def box30498_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram15_run0.bind (run row30498Orientation.signs 32 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a2))).map Grid.toRows)
private def box30498_13_gram15_run32 : Option (Grid 12) := box30498_13_gram15_run32Rows.map Grid.ofRows
private theorem box30498_13_gram15_run32_eq : (box30498_13_gram15_run0.bind (run row30498Orientation.signs 32 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a2)) = box30498_13_gram15_run32 := by decide +kernel

private def box30498_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram15_run32.bind (run row30498Orientation.signs 6 0x95b7b475b794b761b475b175))).map Grid.toRows)
private def box30498_13_gram15_run64 : Option (Grid 12) := box30498_13_gram15_run64Rows.map Grid.ofRows
private theorem box30498_13_gram15_run64_eq : (box30498_13_gram15_run32.bind (run row30498Orientation.signs 6 0x95b7b475b794b761b475b175)) = box30498_13_gram15_run64 := by decide +kernel

private theorem box30498_13_gram15_run : box30498_13_gram14_left.bind (run row30498Orientation.signs 70 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a270a2a0825471b76174a5547174a5547182a031607120807387a270a2a0826072b76287627562615282a0215050a863a787a582a576a275a265a250a2a382a072) = box30498_13_gram15_run64 :=
  run_from_eq row30498Orientation.signs 32 38 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a270a2a0825471b76174a5547174a5547182a031607120807387a270a2a0826072b76287627562615282a0215050a863a787a582a576a275a265a250a2a382a072 box30498_13_gram15_run0_eq (run_from_eq row30498Orientation.signs 32 6 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a2 box30498_13_gram15_run32_eq (box30498_13_gram15_run64_eq))

private def box30498_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram15_run64 0 0 5 10 (36351508681748) false).map Grid.toRows)
private def box30498_13_gram15_left : Option (Grid 12) := box30498_13_gram15_leftRows.map Grid.ofRows
private theorem box30498_13_gram15_left_eq : splitChild? row30498Orientation.signs box30498_13_gram15_run64 0 0 5 10 (36351508681748) false = box30498_13_gram15_left := by decide +kernel

private def box30498_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram15_run64 0 0 5 10 (36351508681748) true).map Grid.toRows)
private def box30498_13_gram15_right : Option (Grid 12) := box30498_13_gram15_rightRows.map Grid.ofRows
private theorem box30498_13_gram15_right_eq : splitChild? row30498Orientation.signs box30498_13_gram15_run64 0 0 5 10 (36351508681748) true = box30498_13_gram15_right := by decide +kernel

private def box30498_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram15_left.bind (run row30498Orientation.signs 3 0x821081a5a152))).map Grid.toRows)
private def box30498_13_gram16_run0 : Option (Grid 12) := box30498_13_gram16_run0Rows.map Grid.ofRows
private theorem box30498_13_gram16_run0_eq : (box30498_13_gram15_left.bind (run row30498Orientation.signs 3 0x821081a5a152)) = box30498_13_gram16_run0 := by decide +kernel

private theorem box30498_13_gram16_run : box30498_13_gram15_left.bind (run row30498Orientation.signs 3 0x821081a5a152) = box30498_13_gram16_run0 :=
  box30498_13_gram16_run0_eq

def box30498_13_gram16 : Tree 12 := .close 3 0x821081a5a152
private theorem box30498_13_gram16_checked : box30498_13_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram16_run (by decide +kernel)

private def box30498_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram15_right.bind (run row30498Orientation.signs 32 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b7949574978398738173807386a270a2a08260827562615254719680b850215050a895b7549798a587a574a582a571a5a185a975b475b765b265b065b79475a265a250a2a152))).map Grid.toRows)
private def box30498_13_gram17_run0 : Option (Grid 12) := box30498_13_gram17_run0Rows.map Grid.ofRows
private theorem box30498_13_gram17_run0_eq : (box30498_13_gram15_right.bind (run row30498Orientation.signs 32 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b7949574978398738173807386a270a2a08260827562615254719680b850215050a895b7549798a587a574a582a571a5a185a975b475b765b265b065b79475a265a250a2a152)) = box30498_13_gram17_run0 := by decide +kernel

private def box30498_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram17_run0.bind (run row30498Orientation.signs 32 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b79495749783))).map Grid.toRows)
private def box30498_13_gram17_run32 : Option (Grid 12) := box30498_13_gram17_run32Rows.map Grid.ofRows
private theorem box30498_13_gram17_run32_eq : (box30498_13_gram17_run0.bind (run row30498Orientation.signs 32 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b79495749783)) = box30498_13_gram17_run32 := by decide +kernel

private def box30498_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram17_run32.bind (run row30498Orientation.signs 32 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a9549783987381738073))).map Grid.toRows)
private def box30498_13_gram17_run64 : Option (Grid 12) := box30498_13_gram17_run64Rows.map Grid.ofRows
private theorem box30498_13_gram17_run64_eq : (box30498_13_gram17_run32.bind (run row30498Orientation.signs 32 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a9549783987381738073)) = box30498_13_gram17_run64 := by decide +kernel

private def box30498_13_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram17_run64.bind (run row30498Orientation.signs 19 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672))).map Grid.toRows)
private def box30498_13_gram17_run96 : Option (Grid 12) := box30498_13_gram17_run96Rows.map Grid.ofRows
private theorem box30498_13_gram17_run96_eq : (box30498_13_gram17_run64.bind (run row30498Orientation.signs 19 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672)) = box30498_13_gram17_run96 := by decide +kernel

private theorem box30498_13_gram17_run : box30498_13_gram15_right.bind (run row30498Orientation.signs 115 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b7949574978398738173807386a270a2a08260827562615254719680b850215050a895b7549798a587a574a582a571a5a185a975b475b765b265b065b79475a265a250a2a152) = box30498_13_gram17_run96 :=
  run_from_eq row30498Orientation.signs 32 83 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b7949574978398738173807386a270a2a08260827562615254719680b850215050a895b7549798a587a574a582a571a5a185a975b475b765b265b065b79475a265a250a2a152 box30498_13_gram17_run0_eq (run_from_eq row30498Orientation.signs 32 51 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b79495749783 box30498_13_gram17_run32_eq (run_from_eq row30498Orientation.signs 32 19 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a9549783987381738073 box30498_13_gram17_run64_eq (box30498_13_gram17_run96_eq)))

def box30498_13_gram17 : Tree 12 := .close 115 0x41b7b497b197b7a697a6ba96719696b597a574a571a5ba75b475b17591a4b7949574a1549672b7626152a942547142519280712095b754b791b7b4974297b7a692a690a696b598a574a5b2a571a521a5a185ba75a975b475b7949574a954978398738173807370a2a0825471b761425182a096809280ba607120b09895b754b7b49792a6908696b5b8a598a587a574a571a5a185ba75a975b475b175b765b065b7949574978398738173807386a270a2a08260827562615254719680b850215050a895b7549798a587a574a582a571a5a185a975b475b765b265b065b79475a265a250a2a152
private theorem box30498_13_gram17_checked : box30498_13_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram17_run (by decide +kernel)

def box30498_13_gram15 : Tree 12 := .split 70 0x95b7b475b794b761b475b175b7945471b76174a5b475b175b7949574b761b475b175b7945471b76174a5b475b175b794b475b794b761b475b175b7945471b761712074a5b475b175817387a270a2a0825471b76174a5547174a5547182a031607120807387a270a2a0826072b76287627562615282a0215050a863a787a582a576a275a265a250a2a382a072 5 10 (36351508681748) box30498_13_gram16 box30498_13_gram17
private theorem box30498_13_gram15_checked : box30498_13_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram15_run box30498_13_gram15_left_eq box30498_13_gram15_right_eq box30498_13_gram16_checked box30498_13_gram17_checked

private def box30498_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram14_right.bind (run row30498Orientation.signs 20 0x327442a5421040a5817361525471712087a587a270a2a08287627562215082a576a265a250a2a072))).map Grid.toRows)
private def box30498_13_gram18_run0 : Option (Grid 12) := box30498_13_gram18_run0Rows.map Grid.ofRows
private theorem box30498_13_gram18_run0_eq : (box30498_13_gram14_right.bind (run row30498Orientation.signs 20 0x327442a5421040a5817361525471712087a587a270a2a08287627562215082a576a265a250a2a072)) = box30498_13_gram18_run0 := by decide +kernel

private theorem box30498_13_gram18_run : box30498_13_gram14_right.bind (run row30498Orientation.signs 20 0x327442a5421040a5817361525471712087a587a270a2a08287627562215082a576a265a250a2a072) = box30498_13_gram18_run0 :=
  box30498_13_gram18_run0_eq

private def box30498_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram18_run0 0 0 5 10 (36351508681748) false).map Grid.toRows)
private def box30498_13_gram18_left : Option (Grid 12) := box30498_13_gram18_leftRows.map Grid.ofRows
private theorem box30498_13_gram18_left_eq : splitChild? row30498Orientation.signs box30498_13_gram18_run0 0 0 5 10 (36351508681748) false = box30498_13_gram18_left := by decide +kernel

private def box30498_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram18_run0 0 0 5 10 (36351508681748) true).map Grid.toRows)
private def box30498_13_gram18_right : Option (Grid 12) := box30498_13_gram18_rightRows.map Grid.ofRows
private theorem box30498_13_gram18_right_eq : splitChild? row30498Orientation.signs box30498_13_gram18_run0 0 0 5 10 (36351508681748) true = box30498_13_gram18_right := by decide +kernel

private def box30498_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram18_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152))).map Grid.toRows)
private def box30498_13_gram19_run0 : Option (Grid 12) := box30498_13_gram19_run0Rows.map Grid.ofRows
private theorem box30498_13_gram19_run0_eq : (box30498_13_gram18_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152)) = box30498_13_gram19_run0 := by decide +kernel

private theorem box30498_13_gram19_run : box30498_13_gram18_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152) = box30498_13_gram19_run0 :=
  box30498_13_gram19_run0_eq

def box30498_13_gram19 : Tree 12 := .close 4 0x10a881a5a185a152
private theorem box30498_13_gram19_checked : box30498_13_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram19_run (by decide +kernel)

private def box30498_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram18_right.bind (run row30498Orientation.signs 32 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5a185b475b1758163615254a16371b761712031a874a521a5a185b175b765817370a2a382a082b7627562615254a1b76187a582a581a521a5a185b26565a2a152))).map Grid.toRows)
private def box30498_13_gram20_run0 : Option (Grid 12) := box30498_13_gram20_run0Rows.map Grid.ofRows
private theorem box30498_13_gram20_run0_eq : (box30498_13_gram18_right.bind (run row30498Orientation.signs 32 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5a185b475b1758163615254a16371b761712031a874a521a5a185b175b765817370a2a382a082b7627562615254a1b76187a582a581a521a5a185b26565a2a152)) = box30498_13_gram20_run0 := by decide +kernel

private def box30498_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram20_run0.bind (run row30498Orientation.signs 32 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5))).map Grid.toRows)
private def box30498_13_gram20_run32 : Option (Grid 12) := box30498_13_gram20_run32Rows.map Grid.ofRows
private theorem box30498_13_gram20_run32_eq : (box30498_13_gram20_run0.bind (run row30498Orientation.signs 32 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5)) = box30498_13_gram20_run32 := by decide +kernel

private def box30498_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram20_run32.bind (run row30498Orientation.signs 16 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5))).map Grid.toRows)
private def box30498_13_gram20_run64 : Option (Grid 12) := box30498_13_gram20_run64Rows.map Grid.ofRows
private theorem box30498_13_gram20_run64_eq : (box30498_13_gram20_run32.bind (run row30498Orientation.signs 16 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5)) = box30498_13_gram20_run64 := by decide +kernel

private theorem box30498_13_gram20_run : box30498_13_gram18_right.bind (run row30498Orientation.signs 80 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5a185b475b1758163615254a16371b761712031a874a521a5a185b175b765817370a2a382a082b7627562615254a1b76187a582a581a521a5a185b26565a2a152) = box30498_13_gram20_run64 :=
  run_from_eq row30498Orientation.signs 32 48 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5a185b475b1758163615254a16371b761712031a874a521a5a185b175b765817370a2a382a082b7627562615254a1b76187a582a581a521a5a185b26565a2a152 box30498_13_gram20_run0_eq (run_from_eq row30498Orientation.signs 32 16 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5 box30498_13_gram20_run32_eq (box30498_13_gram20_run64_eq))

def box30498_13_gram20 : Tree 12 := .close 80 0x719696b591a49574714354a26152425143b931a895b754b7b49797a574a521a5a185a975b4759175b794a9548163615254a16371b761b36195b754b7b49774a571a521a5a185a975b475b175b7948163615254a16371b76131a874a571a521a5a185b475b1758163615254a16371b761712031a874a521a5a185b175b765817370a2a382a082b7627562615254a1b76187a582a581a521a5a185b26565a2a152
private theorem box30498_13_gram20_checked : box30498_13_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram20_run (by decide +kernel)

def box30498_13_gram18 : Tree 12 := .split 20 0x327442a5421040a5817361525471712087a587a270a2a08287627562215082a576a265a250a2a072 5 10 (36351508681748) box30498_13_gram19 box30498_13_gram20
private theorem box30498_13_gram18_checked : box30498_13_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram18_run box30498_13_gram18_left_eq box30498_13_gram18_right_eq box30498_13_gram19_checked box30498_13_gram20_checked

def box30498_13_gram14 : Tree 12 := .split 2 0xb05150a2 2 10 (-82387224324217) box30498_13_gram15 box30498_13_gram18
theorem box30498_13_gram14_checked : box30498_13_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram14_run box30498_13_gram14_left_eq box30498_13_gram14_right_eq box30498_13_gram15_checked box30498_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
