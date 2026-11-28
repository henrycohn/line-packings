module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram767_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_13_gram768_run0 : Option (Grid 12) := box27686_13_gram768_run0Rows.map Grid.ofRows
private theorem box27686_13_gram768_run0_eq : (box27686_13_gram767_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_13_gram768_run0 := by decide +kernel

private theorem box27686_13_gram768_run : box27686_13_gram767_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_13_gram768_run0 :=
  box27686_13_gram768_run0_eq

private def box27686_13_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram768_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram768_left : Option (Grid 12) := box27686_13_gram768_leftRows.map Grid.ofRows
private theorem box27686_13_gram768_left_eq : splitChild? row27686Orientation.signs box27686_13_gram768_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram768_left := by decide +kernel

private def box27686_13_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram768_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram768_right : Option (Grid 12) := box27686_13_gram768_rightRows.map Grid.ofRows
private theorem box27686_13_gram768_right_eq : splitChild? row27686Orientation.signs box27686_13_gram768_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram768_right := by decide +kernel

private def box27686_13_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram768_left.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193978391839173817387a19840917484938193a9839783a27321739843914387a184a14371403184a084903270983084a743a78173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_13_gram769_run0 : Option (Grid 12) := box27686_13_gram769_run0Rows.map Grid.ofRows
private theorem box27686_13_gram769_run0_eq : (box27686_13_gram768_left.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193978391839173817387a19840917484938193a9839783a27321739843914387a184a14371403184a084903270983084a743a78173a073807387a1a471a3717031)) = box27686_13_gram769_run0 := by decide +kernel

private def box27686_13_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram769_run0.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193))).map Grid.toRows)
private def box27686_13_gram769_run32 : Option (Grid 12) := box27686_13_gram769_run32Rows.map Grid.ofRows
private theorem box27686_13_gram769_run32_eq : (box27686_13_gram769_run0.bind (run row27686Orientation.signs 32 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193)) = box27686_13_gram769_run32 := by decide +kernel

private def box27686_13_gram769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram769_run32.bind (run row27686Orientation.signs 21 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b1979174819397839183))).map Grid.toRows)
private def box27686_13_gram769_run64 : Option (Grid 12) := box27686_13_gram769_run64Rows.map Grid.ofRows
private theorem box27686_13_gram769_run64_eq : (box27686_13_gram769_run32.bind (run row27686Orientation.signs 21 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b1979174819397839183)) = box27686_13_gram769_run64 := by decide +kernel

private theorem box27686_13_gram769_run : box27686_13_gram768_left.bind (run row27686Orientation.signs 85 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193978391839173817387a19840917484938193a9839783a27321739843914387a184a14371403184a084903270983084a743a78173a073807387a1a471a3717031) = box27686_13_gram769_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193978391839173817387a19840917484938193a9839783a27321739843914387a184a14371403184a084903270983084a743a78173a073807387a1a471a3717031 box27686_13_gram769_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193 box27686_13_gram769_run32_eq (box27686_13_gram769_run64_eq))

def box27686_13_gram769 : Tree 12 := .close 85 0xb0988073b07287a1b781b28170818271984187419031803184909840b198b297b197917481939783918382738173807387a1b7814081847187419731903192a084909840b184a97491748193b7839783b18391838173807387a1a0814081847187319031b39891748193978391839173817387a19840917484938193a9839783a27321739843914387a184a14371403184a084903270983084a743a78173a073807387a1a471a3717031
private theorem box27686_13_gram769_checked : box27686_13_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram769_run (by decide +kernel)

private def box27686_13_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram768_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_13_gram770_run0 : Option (Grid 12) := box27686_13_gram770_run0Rows.map Grid.ofRows
private theorem box27686_13_gram770_run0_eq : (box27686_13_gram768_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram770_run0 := by decide +kernel

private theorem box27686_13_gram770_run : box27686_13_gram768_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram770_run0 :=
  box27686_13_gram770_run0_eq

private def box27686_13_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram770_run0 0 0 1 10 (78657869258930) false).map Grid.toRows)
private def box27686_13_gram770_left : Option (Grid 12) := box27686_13_gram770_leftRows.map Grid.ofRows
private theorem box27686_13_gram770_left_eq : splitChild? row27686Orientation.signs box27686_13_gram770_run0 0 0 1 10 (78657869258930) false = box27686_13_gram770_left := by decide +kernel

private def box27686_13_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram770_run0 0 0 1 10 (78657869258930) true).map Grid.toRows)
private def box27686_13_gram770_right : Option (Grid 12) := box27686_13_gram770_rightRows.map Grid.ofRows
private theorem box27686_13_gram770_right_eq : splitChild? row27686Orientation.signs box27686_13_gram770_run0 0 0 1 10 (78657869258930) true = box27686_13_gram770_right := by decide +kernel

private def box27686_13_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram770_left.bind (run row27686Orientation.signs 12 0x765387a14051632081735073607287a15471537175a1a471))).map Grid.toRows)
private def box27686_13_gram771_run0 : Option (Grid 12) := box27686_13_gram771_run0Rows.map Grid.ofRows
private theorem box27686_13_gram771_run0_eq : (box27686_13_gram770_left.bind (run row27686Orientation.signs 12 0x765387a14051632081735073607287a15471537175a1a471)) = box27686_13_gram771_run0 := by decide +kernel

private theorem box27686_13_gram771_run : box27686_13_gram770_left.bind (run row27686Orientation.signs 12 0x765387a14051632081735073607287a15471537175a1a471) = box27686_13_gram771_run0 :=
  box27686_13_gram771_run0_eq

private def box27686_13_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram771_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram771_left : Option (Grid 12) := box27686_13_gram771_leftRows.map Grid.ofRows
private theorem box27686_13_gram771_left_eq : splitChild? row27686Orientation.signs box27686_13_gram771_run0 0 0 3 7 (92565173774583) false = box27686_13_gram771_left := by decide +kernel

private def box27686_13_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram771_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram771_right : Option (Grid 12) := box27686_13_gram771_rightRows.map Grid.ofRows
private theorem box27686_13_gram771_right_eq : splitChild? row27686Orientation.signs box27686_13_gram771_run0 0 0 3 7 (92565173774583) true = box27686_13_gram771_right := by decide +kernel

private def box27686_13_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram771_left.bind (run row27686Orientation.signs 32 0x85628671826186106187608752866175826586738273817380736072763287a185a163a886a5a68585738173a6537653635287a185a1857132706320527381732173a371537170313270))).map Grid.toRows)
private def box27686_13_gram772_run0 : Option (Grid 12) := box27686_13_gram772_run0Rows.map Grid.ofRows
private theorem box27686_13_gram772_run0_eq : (box27686_13_gram771_left.bind (run row27686Orientation.signs 32 0x85628671826186106187608752866175826586738273817380736072763287a185a163a886a5a68585738173a6537653635287a185a1857132706320527381732173a371537170313270)) = box27686_13_gram772_run0 := by decide +kernel

private def box27686_13_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram772_run0.bind (run row27686Orientation.signs 5 0x85628671826186106187))).map Grid.toRows)
private def box27686_13_gram772_run32 : Option (Grid 12) := box27686_13_gram772_run32Rows.map Grid.ofRows
private theorem box27686_13_gram772_run32_eq : (box27686_13_gram772_run0.bind (run row27686Orientation.signs 5 0x85628671826186106187)) = box27686_13_gram772_run32 := by decide +kernel

private theorem box27686_13_gram772_run : box27686_13_gram771_left.bind (run row27686Orientation.signs 37 0x85628671826186106187608752866175826586738273817380736072763287a185a163a886a5a68585738173a6537653635287a185a1857132706320527381732173a371537170313270) = box27686_13_gram772_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x85628671826186106187608752866175826586738273817380736072763287a185a163a886a5a68585738173a6537653635287a185a1857132706320527381732173a371537170313270 box27686_13_gram772_run0_eq (box27686_13_gram772_run32_eq)

def box27686_13_gram772 : Tree 12 := .close 37 0x85628671826186106187608752866175826586738273817380736072763287a185a163a886a5a68585738173a6537653635287a185a1857132706320527381732173a371537170313270
private theorem box27686_13_gram772_checked : box27686_13_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram772_run (by decide +kernel)

private def box27686_13_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram771_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a185a184a1867185717621849061a59783817321738073a6537653635287a14051503184a0849032709830632052738173a073807350736072a371537170313270))).map Grid.toRows)
private def box27686_13_gram773_run0 : Option (Grid 12) := box27686_13_gram773_run0Rows.map Grid.ofRows
private theorem box27686_13_gram773_run0_eq : (box27686_13_gram771_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a185a184a1867185717621849061a59783817321738073a6537653635287a14051503184a0849032709830632052738173a073807350736072a371537170313270)) = box27686_13_gram773_run0 := by decide +kernel

private def box27686_13_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram773_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a1))).map Grid.toRows)
private def box27686_13_gram773_run32 : Option (Grid 12) := box27686_13_gram773_run32Rows.map Grid.ofRows
private theorem box27686_13_gram773_run32_eq : (box27686_13_gram773_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a1)) = box27686_13_gram773_run32 := by decide +kernel

private theorem box27686_13_gram773_run : box27686_13_gram771_right.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a185a184a1867185717621849061a59783817321738073a6537653635287a14051503184a0849032709830632052738173a073807350736072a371537170313270) = box27686_13_gram773_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a185a184a1867185717621849061a59783817321738073a6537653635287a14051503184a0849032709830632052738173a073807350736072a371537170313270 box27686_13_gram773_run0_eq (box27686_13_gram773_run32_eq)

def box27686_13_gram773 : Tree 12 := .close 51 0x63b996b8b39898b6967563759783867195417621984096b886756175918385739173817387a185a184a1867185717621849061a59783817321738073a6537653635287a14051503184a0849032709830632052738173a073807350736072a371537170313270
private theorem box27686_13_gram773_checked : box27686_13_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram771_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram773_run (by decide +kernel)

def box27686_13_gram771 : Tree 12 := .split 12 0x765387a14051632081735073607287a15471537175a1a471 3 7 (92565173774583) box27686_13_gram772 box27686_13_gram773
private theorem box27686_13_gram771_checked : box27686_13_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram770_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram771_run box27686_13_gram771_left_eq box27686_13_gram771_right_eq box27686_13_gram772_checked box27686_13_gram773_checked

private def box27686_13_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram770_right.bind (run row27686Orientation.signs 15 0x765387a14051503198306320817380735073607287a15471537175a1a471))).map Grid.toRows)
private def box27686_13_gram774_run0 : Option (Grid 12) := box27686_13_gram774_run0Rows.map Grid.ofRows
private theorem box27686_13_gram774_run0_eq : (box27686_13_gram770_right.bind (run row27686Orientation.signs 15 0x765387a14051503198306320817380735073607287a15471537175a1a471)) = box27686_13_gram774_run0 := by decide +kernel

private theorem box27686_13_gram774_run : box27686_13_gram770_right.bind (run row27686Orientation.signs 15 0x765387a14051503198306320817380735073607287a15471537175a1a471) = box27686_13_gram774_run0 :=
  box27686_13_gram774_run0_eq

private def box27686_13_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram774_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram774_left : Option (Grid 12) := box27686_13_gram774_leftRows.map Grid.ofRows
private theorem box27686_13_gram774_left_eq : splitChild? row27686Orientation.signs box27686_13_gram774_run0 0 0 3 7 (92565173774583) false = box27686_13_gram774_left := by decide +kernel

private def box27686_13_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram774_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram774_right : Option (Grid 12) := box27686_13_gram774_rightRows.map Grid.ofRows
private theorem box27686_13_gram774_right_eq : splitChild? row27686Orientation.signs box27686_13_gram774_run0 0 0 3 7 (92565173774583) true = box27686_13_gram774_right := by decide +kernel

private def box27686_13_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram774_left.bind (run row27686Orientation.signs 32 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5a685a273817321738073a6537653a072635287a184a1405184a084903270632043a7a974a98397838573a27352738173a07380735073a072a371537170313270))).map Grid.toRows)
private def box27686_13_gram775_run0 : Option (Grid 12) := box27686_13_gram775_run0Rows.map Grid.ofRows
private theorem box27686_13_gram775_run0_eq : (box27686_13_gram774_left.bind (run row27686Orientation.signs 32 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5a685a273817321738073a6537653a072635287a184a1405184a084903270632043a7a974a98397838573a27352738173a07380735073a072a371537170313270)) = box27686_13_gram775_run0 := by decide +kernel

private def box27686_13_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram775_run0.bind (run row27686Orientation.signs 32 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5))).map Grid.toRows)
private def box27686_13_gram775_run32 : Option (Grid 12) := box27686_13_gram775_run32Rows.map Grid.ofRows
private theorem box27686_13_gram775_run32_eq : (box27686_13_gram775_run0.bind (run row27686Orientation.signs 32 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5)) = box27686_13_gram775_run32 := by decide +kernel

private theorem box27686_13_gram775_run : box27686_13_gram774_left.bind (run row27686Orientation.signs 64 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5a685a273817321738073a6537653a072635287a184a1405184a084903270632043a7a974a98397838573a27352738173a07380735073a072a371537170313270) = box27686_13_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5a685a273817321738073a6537653a072635287a184a1405184a084903270632043a7a974a98397838573a27352738173a07380735073a072a371537170313270 box27686_13_gram775_run0_eq (box27686_13_gram775_run32_eq)

def box27686_13_gram775 : Tree 12 := .close 64 0xa086807660846493a6838673807387636453967263726072763287a17681a67164716371762196b863a861759783817387a18671a621762192a08490984061a5a685a273817321738073a6537653a072635287a184a1405184a084903270632043a7a974a98397838573a27352738173a07380735073a072a371537170313270
private theorem box27686_13_gram775_checked : box27686_13_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram774_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram775_run (by decide +kernel)

private def box27686_13_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram774_right.bind (run row27686Orientation.signs 32 0x409898b69675978386719541762196b886756175857387a184a18671762161a581732173a65376539143635287a1405184a0849032709830632052738173a07380735073a0726072a371437170313270))).map Grid.toRows)
private def box27686_13_gram776_run0 : Option (Grid 12) := box27686_13_gram776_run0Rows.map Grid.ofRows
private theorem box27686_13_gram776_run0_eq : (box27686_13_gram774_right.bind (run row27686Orientation.signs 32 0x409898b69675978386719541762196b886756175857387a184a18671762161a581732173a65376539143635287a1405184a0849032709830632052738173a07380735073a0726072a371437170313270)) = box27686_13_gram776_run0 := by decide +kernel

private def box27686_13_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram776_run0.bind (run row27686Orientation.signs 8 0x409898b69675978386719541762196b8))).map Grid.toRows)
private def box27686_13_gram776_run32 : Option (Grid 12) := box27686_13_gram776_run32Rows.map Grid.ofRows
private theorem box27686_13_gram776_run32_eq : (box27686_13_gram776_run0.bind (run row27686Orientation.signs 8 0x409898b69675978386719541762196b8)) = box27686_13_gram776_run32 := by decide +kernel

private theorem box27686_13_gram776_run : box27686_13_gram774_right.bind (run row27686Orientation.signs 40 0x409898b69675978386719541762196b886756175857387a184a18671762161a581732173a65376539143635287a1405184a0849032709830632052738173a07380735073a0726072a371437170313270) = box27686_13_gram776_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b69675978386719541762196b886756175857387a184a18671762161a581732173a65376539143635287a1405184a0849032709830632052738173a07380735073a0726072a371437170313270 box27686_13_gram776_run0_eq (box27686_13_gram776_run32_eq)

def box27686_13_gram776 : Tree 12 := .close 40 0x409898b69675978386719541762196b886756175857387a184a18671762161a581732173a65376539143635287a1405184a0849032709830632052738173a07380735073a0726072a371437170313270
private theorem box27686_13_gram776_checked : box27686_13_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram774_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram776_run (by decide +kernel)

def box27686_13_gram774 : Tree 12 := .split 15 0x765387a14051503198306320817380735073607287a15471537175a1a471 3 7 (92565173774583) box27686_13_gram775 box27686_13_gram776
private theorem box27686_13_gram774_checked : box27686_13_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram770_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram774_run box27686_13_gram774_left_eq box27686_13_gram774_right_eq box27686_13_gram775_checked box27686_13_gram776_checked

def box27686_13_gram770 : Tree 12 := .split 1 0x7031 1 10 (78657869258930) box27686_13_gram771 box27686_13_gram774
private theorem box27686_13_gram770_checked : box27686_13_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram770_run box27686_13_gram770_left_eq box27686_13_gram770_right_eq box27686_13_gram771_checked box27686_13_gram774_checked

def box27686_13_gram768 : Tree 12 := .split 3 0x923032707031 1 7 (-32215663721436) box27686_13_gram769 box27686_13_gram770
theorem box27686_13_gram768_checked : box27686_13_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram768_run box27686_13_gram768_left_eq box27686_13_gram768_right_eq box27686_13_gram769_checked box27686_13_gram770_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
