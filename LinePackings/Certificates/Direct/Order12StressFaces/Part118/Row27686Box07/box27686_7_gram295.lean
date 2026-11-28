module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram271_right.bind (run row27686Orientation.signs 7 0x9541327092304375a47154717031))).map Grid.toRows)
private def box27686_7_gram295_run0 : Option (Grid 12) := box27686_7_gram295_run0Rows.map Grid.ofRows
private theorem box27686_7_gram295_run0_eq : (box27686_7_gram271_right.bind (run row27686Orientation.signs 7 0x9541327092304375a47154717031)) = box27686_7_gram295_run0 := by decide +kernel

private theorem box27686_7_gram295_run : box27686_7_gram271_right.bind (run row27686Orientation.signs 7 0x9541327092304375a47154717031) = box27686_7_gram295_run0 :=
  box27686_7_gram295_run0_eq

private def box27686_7_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram295_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram295_left : Option (Grid 12) := box27686_7_gram295_leftRows.map Grid.ofRows
private theorem box27686_7_gram295_left_eq : splitChild? row27686Orientation.signs box27686_7_gram295_run0 0 0 1 10 (134803401766387) false = box27686_7_gram295_left := by decide +kernel

private def box27686_7_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram295_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram295_right : Option (Grid 12) := box27686_7_gram295_rightRows.map Grid.ofRows
private theorem box27686_7_gram295_right_eq : splitChild? row27686Orientation.signs box27686_7_gram295_run0 0 0 1 10 (134803401766387) true = box27686_7_gram295_right := by decide +kernel

private def box27686_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram295_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_7_gram296_run0 : Option (Grid 12) := box27686_7_gram296_run0Rows.map Grid.ofRows
private theorem box27686_7_gram296_run0_eq : (box27686_7_gram295_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_7_gram296_run0 := by decide +kernel

private theorem box27686_7_gram296_run : box27686_7_gram295_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_7_gram296_run0 :=
  box27686_7_gram296_run0_eq

private def box27686_7_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram296_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram296_left : Option (Grid 12) := box27686_7_gram296_leftRows.map Grid.ofRows
private theorem box27686_7_gram296_left_eq : splitChild? row27686Orientation.signs box27686_7_gram296_run0 0 0 3 7 (196549327751) false = box27686_7_gram296_left := by decide +kernel

private def box27686_7_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram296_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram296_right : Option (Grid 12) := box27686_7_gram296_rightRows.map Grid.ofRows
private theorem box27686_7_gram296_right_eq : splitChild? row27686Orientation.signs box27686_7_gram296_run0 0 0 3 7 (196549327751) true = box27686_7_gram296_right := by decide +kernel

private def box27686_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram296_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173615221306320321052732173537191402130321075a3217340312130321021736072a3714371))).map Grid.toRows)
private def box27686_7_gram297_run0 : Option (Grid 12) := box27686_7_gram297_run0Rows.map Grid.ofRows
private theorem box27686_7_gram297_run0_eq : (box27686_7_gram296_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173615221306320321052732173537191402130321075a3217340312130321021736072a3714371)) = box27686_7_gram297_run0 := by decide +kernel

private def box27686_7_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram297_run0.bind (run row27686Orientation.signs 5 0x61a5a6212130321061a5))).map Grid.toRows)
private def box27686_7_gram297_run32 : Option (Grid 12) := box27686_7_gram297_run32Rows.map Grid.ofRows
private theorem box27686_7_gram297_run32_eq : (box27686_7_gram297_run0.bind (run row27686Orientation.signs 5 0x61a5a6212130321061a5)) = box27686_7_gram297_run32 := by decide +kernel

private theorem box27686_7_gram297_run : box27686_7_gram296_left.bind (run row27686Orientation.signs 37 0x61a5a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173615221306320321052732173537191402130321075a3217340312130321021736072a3714371) = box27686_7_gram297_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173615221306320321052732173537191402130321075a3217340312130321021736072a3714371 box27686_7_gram297_run0_eq (box27686_7_gram297_run32_eq)

private def box27686_7_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram297_run32 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram297_left : Option (Grid 12) := box27686_7_gram297_leftRows.map Grid.ofRows
private theorem box27686_7_gram297_left_eq : splitChild? row27686Orientation.signs box27686_7_gram297_run32 0 0 1 7 (-76084880933175) false = box27686_7_gram297_left := by decide +kernel

private def box27686_7_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram297_run32 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram297_right : Option (Grid 12) := box27686_7_gram297_rightRows.map Grid.ofRows
private theorem box27686_7_gram297_right_eq : splitChild? row27686Orientation.signs box27686_7_gram297_run32 0 0 1 7 (-76084880933175) true = box27686_7_gram297_right := by decide +kernel

private def box27686_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram297_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a273827381732173807360528091987184719741a041504150314031a621a94084302130321061a587a380a3a27352732173a073914375a1a471a371537143717031a621))).map Grid.toRows)
private def box27686_7_gram298_run0 : Option (Grid 12) := box27686_7_gram298_run0Rows.map Grid.ofRows
private theorem box27686_7_gram298_run0_eq : (box27686_7_gram297_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a273827381732173807360528091987184719741a041504150314031a621a94084302130321061a587a380a3a27352732173a073914375a1a471a371537143717031a621)) = box27686_7_gram298_run0 := by decide +kernel

private def box27686_7_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram298_run0.bind (run row27686Orientation.signs 28 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a2738273))).map Grid.toRows)
private def box27686_7_gram298_run32 : Option (Grid 12) := box27686_7_gram298_run32Rows.map Grid.ofRows
private theorem box27686_7_gram298_run32_eq : (box27686_7_gram298_run0.bind (run row27686Orientation.signs 28 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a2738273)) = box27686_7_gram298_run32 := by decide +kernel

private theorem box27686_7_gram298_run : box27686_7_gram297_left.bind (run row27686Orientation.signs 60 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a273827381732173807360528091987184719741a041504150314031a621a94084302130321061a587a380a3a27352732173a073914375a1a471a371537143717031a621) = box27686_7_gram298_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a273827381732173807360528091987184719741a041504150314031a621a94084302130321061a587a380a3a27352732173a073914375a1a471a371537143717031a621 box27686_7_gram298_run0_eq (box27686_7_gram298_run32_eq)

def box27686_7_gram298 : Tree 12 := .close 60 0x8621619086b996b898b661a5917482a390a3a9839783a273827381738741a6218621984021309610321061a582a390a38493a983a273827381732173807360528091987184719741a041504150314031a621a94084302130321061a587a380a3a27352732173a073914375a1a471a371537143717031a621
private theorem box27686_7_gram298_checked : box27686_7_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram298_run (by decide +kernel)

private def box27686_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram297_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273827381732173a073807376a26352703280919871974197314031a6212130321061a587a3a27352732173914387a175a1a471a371537143717031a62121303210))).map Grid.toRows)
private def box27686_7_gram299_run0 : Option (Grid 12) := box27686_7_gram299_run0Rows.map Grid.ofRows
private theorem box27686_7_gram299_run0_eq : (box27686_7_gram297_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273827381732173a073807376a26352703280919871974197314031a6212130321061a587a3a27352732173914387a175a1a471a371537143717031a62121303210)) = box27686_7_gram299_run0 := by decide +kernel

private def box27686_7_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram299_run0.bind (run row27686Orientation.signs 24 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273))).map Grid.toRows)
private def box27686_7_gram299_run32 : Option (Grid 12) := box27686_7_gram299_run32Rows.map Grid.ofRows
private theorem box27686_7_gram299_run32_eq : (box27686_7_gram299_run0.bind (run row27686Orientation.signs 24 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273)) = box27686_7_gram299_run32 := by decide +kernel

private theorem box27686_7_gram299_run : box27686_7_gram297_right.bind (run row27686Orientation.signs 56 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273827381732173a073807376a26352703280919871974197314031a6212130321061a587a3a27352732173914387a175a1a471a371537143717031a62121303210) = box27686_7_gram299_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273827381732173a073807376a26352703280919871974197314031a6212130321061a587a3a27352732173914387a175a1a471a371537143717031a62121303210 box27686_7_gram299_run0_eq (box27686_7_gram299_run32_eq)

def box27686_7_gram299 : Tree 12 := .close 56 0x63a996b863b8b39898b6a693a983967197419731a621862176216321a940984091402130321061a582a384938473a273827381732173a073807376a26352703280919871974197314031a6212130321061a587a3a27352732173914387a175a1a471a371537143717031a62121303210
private theorem box27686_7_gram299_checked : box27686_7_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram297_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram299_run (by decide +kernel)

def box27686_7_gram297 : Tree 12 := .split 37 0x61a5a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a2732173615221306320321052732173537191402130321075a3217340312130321021736072a3714371 1 7 (-76084880933175) box27686_7_gram298 box27686_7_gram299
private theorem box27686_7_gram297_checked : box27686_7_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram296_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram297_run box27686_7_gram297_left_eq box27686_7_gram297_right_eq box27686_7_gram298_checked box27686_7_gram299_checked

private def box27686_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram296_right.bind (run row27686Orientation.signs 19 0x2173213032102173213032102173213032102173213032102130321075a3537121302173a371))).map Grid.toRows)
private def box27686_7_gram300_run0 : Option (Grid 12) := box27686_7_gram300_run0Rows.map Grid.ofRows
private theorem box27686_7_gram300_run0_eq : (box27686_7_gram296_right.bind (run row27686Orientation.signs 19 0x2173213032102173213032102173213032102173213032102130321075a3537121302173a371)) = box27686_7_gram300_run0 := by decide +kernel

private theorem box27686_7_gram300_run : box27686_7_gram296_right.bind (run row27686Orientation.signs 19 0x2173213032102173213032102173213032102173213032102130321075a3537121302173a371) = box27686_7_gram300_run0 :=
  box27686_7_gram300_run0_eq

private def box27686_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram300_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram300_left : Option (Grid 12) := box27686_7_gram300_leftRows.map Grid.ofRows
private theorem box27686_7_gram300_left_eq : splitChild? row27686Orientation.signs box27686_7_gram300_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram300_left := by decide +kernel

private def box27686_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram300_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram300_right : Option (Grid 12) := box27686_7_gram300_rightRows.map Grid.ofRows
private theorem box27686_7_gram300_right_eq : splitChild? row27686Orientation.signs box27686_7_gram300_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram300_right := by decide +kernel

private def box27686_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram300_left.bind (run row27686Orientation.signs 32 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5917475a390a38493a983978385735273817321738073987185715471537197314031a940321087a375a32173a0739143637275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_7_gram301_run0 : Option (Grid 12) := box27686_7_gram301_run0Rows.map Grid.ofRows
private theorem box27686_7_gram301_run0_eq : (box27686_7_gram300_left.bind (run row27686Orientation.signs 32 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5917475a390a38493a983978385735273817321738073987185715471537197314031a940321087a375a32173a0739143637275a1a471a3715371437170313210)) = box27686_7_gram301_run0 := by decide +kernel

private def box27686_7_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram301_run0.bind (run row27686Orientation.signs 32 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5))).map Grid.toRows)
private def box27686_7_gram301_run32 : Option (Grid 12) := box27686_7_gram301_run32Rows.map Grid.ofRows
private theorem box27686_7_gram301_run32_eq : (box27686_7_gram301_run0.bind (run row27686Orientation.signs 32 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5)) = box27686_7_gram301_run32 := by decide +kernel

private def box27686_7_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram301_run32.bind (run row27686Orientation.signs 19 0x76a1a6917691968197318621a940984086b996b861a591749783908382739173817321738073))).map Grid.toRows)
private def box27686_7_gram301_run64 : Option (Grid 12) := box27686_7_gram301_run64Rows.map Grid.ofRows
private theorem box27686_7_gram301_run64_eq : (box27686_7_gram301_run32.bind (run row27686Orientation.signs 19 0x76a1a6917691968197318621a940984086b996b861a591749783908382739173817321738073)) = box27686_7_gram301_run64 := by decide +kernel

private theorem box27686_7_gram301_run : box27686_7_gram300_left.bind (run row27686Orientation.signs 83 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5917475a390a38493a983978385735273817321738073987185715471537197314031a940321087a375a32173a0739143637275a1a471a3715371437170313210) = box27686_7_gram301_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5917475a390a38493a983978385735273817321738073987185715471537197314031a940321087a375a32173a0739143637275a1a471a3715371437170313210 box27686_7_gram301_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5 box27686_7_gram301_run32_eq (box27686_7_gram301_run64_eq))

def box27686_7_gram301 : Tree 12 := .close 83 0x76a1a6917691968197318621a940984086b996b861a59174978390838273917381732173807387a196a1a091809184718741a62186219840321061a5917490a38493a9839783a2738273917381732173a65363528091847153718741a94098409140321084a5917475a390a38493a983978385735273817321738073987185715471537197314031a940321087a375a32173a0739143637275a1a471a3715371437170313210
private theorem box27686_7_gram301_checked : box27686_7_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram301_run (by decide +kernel)

private def box27686_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram300_right.bind (run row27686Orientation.signs 32 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473a2738273817321738073a6537653635280919871537197314031a9402130321087a375a352732173a0739143637287a175a1a471a37163715371437170313210))).map Grid.toRows)
private def box27686_7_gram302_run0 : Option (Grid 12) := box27686_7_gram302_run0Rows.map Grid.ofRows
private theorem box27686_7_gram302_run0_eq : (box27686_7_gram300_right.bind (run row27686Orientation.signs 32 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473a2738273817321738073a6537653635280919871537197314031a9402130321087a375a352732173a0739143637287a175a1a471a37163715371437170313210)) = box27686_7_gram302_run0 := by decide +kernel

private def box27686_7_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram302_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473))).map Grid.toRows)
private def box27686_7_gram302_run32 : Option (Grid 12) := box27686_7_gram302_run32Rows.map Grid.ofRows
private theorem box27686_7_gram302_run32_eq : (box27686_7_gram302_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473)) = box27686_7_gram302_run32 := by decide +kernel

private def box27686_7_gram302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram302_run32.bind (run row27686Orientation.signs 7 0x719696a561a5a693975395439562))).map Grid.toRows)
private def box27686_7_gram302_run64 : Option (Grid 12) := box27686_7_gram302_run64Rows.map Grid.ofRows
private theorem box27686_7_gram302_run64_eq : (box27686_7_gram302_run32.bind (run row27686Orientation.signs 7 0x719696a561a5a693975395439562)) = box27686_7_gram302_run64 := by decide +kernel

private theorem box27686_7_gram302_run : box27686_7_gram300_right.bind (run row27686Orientation.signs 71 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473a2738273817321738073a6537653635280919871537197314031a9402130321087a375a352732173a0739143637287a175a1a471a37163715371437170313210) = box27686_7_gram302_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473a2738273817321738073a6537653635280919871537197314031a9402130321087a375a352732173a0739143637287a175a1a471a37163715371437170313210 box27686_7_gram302_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473 box27686_7_gram302_run32_eq (box27686_7_gram302_run64_eq))

def box27686_7_gram302 : Tree 12 := .close 71 0x719696a561a5a6939753954395627632967154719741a62176216321a94091402130321096b861a592a390a3a9839783a27352732173a6218621a94098402130321061a582a390a38493a9838473a2738273817321738073a6537653635280919871537197314031a9402130321087a375a352732173a0739143637287a175a1a471a37163715371437170313210
private theorem box27686_7_gram302_checked : box27686_7_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram302_run (by decide +kernel)

def box27686_7_gram300 : Tree 12 := .split 19 0x2173213032102173213032102173213032102173213032102130321075a3537121302173a371 1 7 (-76084880933175) box27686_7_gram301 box27686_7_gram302
private theorem box27686_7_gram300_checked : box27686_7_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram300_run box27686_7_gram300_left_eq box27686_7_gram300_right_eq box27686_7_gram301_checked box27686_7_gram302_checked

def box27686_7_gram296 : Tree 12 := .split 2 0x75a1a941 3 7 (196549327751) box27686_7_gram297 box27686_7_gram300
private theorem box27686_7_gram296_checked : box27686_7_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram296_run box27686_7_gram296_left_eq box27686_7_gram296_right_eq box27686_7_gram297_checked box27686_7_gram300_checked

private def box27686_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram295_right.bind (run row27686Orientation.signs 13 0x32102173321021735031213032102173537175a1a371a9412130))).map Grid.toRows)
private def box27686_7_gram303_run0 : Option (Grid 12) := box27686_7_gram303_run0Rows.map Grid.ofRows
private theorem box27686_7_gram303_run0_eq : (box27686_7_gram295_right.bind (run row27686Orientation.signs 13 0x32102173321021735031213032102173537175a1a371a9412130)) = box27686_7_gram303_run0 := by decide +kernel

private theorem box27686_7_gram303_run : box27686_7_gram295_right.bind (run row27686Orientation.signs 13 0x32102173321021735031213032102173537175a1a371a9412130) = box27686_7_gram303_run0 :=
  box27686_7_gram303_run0_eq

private def box27686_7_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram303_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram303_left : Option (Grid 12) := box27686_7_gram303_leftRows.map Grid.ofRows
private theorem box27686_7_gram303_left_eq : splitChild? row27686Orientation.signs box27686_7_gram303_run0 0 0 3 7 (196549327751) false = box27686_7_gram303_left := by decide +kernel

private def box27686_7_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram303_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram303_right : Option (Grid 12) := box27686_7_gram303_rightRows.map Grid.ofRows
private theorem box27686_7_gram303_right_eq : splitChild? row27686Orientation.signs box27686_7_gram303_run0 0 0 3 7 (196549327751) true = box27686_7_gram303_right := by decide +kernel

private def box27686_7_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram303_left.bind (run row27686Orientation.signs 30 0x61a5a2732173a6212130321061a52173a653765363529140213063203210a27352732173605240312130321087a375a3527321737032a37153714371))).map Grid.toRows)
private def box27686_7_gram304_run0 : Option (Grid 12) := box27686_7_gram304_run0Rows.map Grid.ofRows
private theorem box27686_7_gram304_run0_eq : (box27686_7_gram303_left.bind (run row27686Orientation.signs 30 0x61a5a2732173a6212130321061a52173a653765363529140213063203210a27352732173605240312130321087a375a3527321737032a37153714371)) = box27686_7_gram304_run0 := by decide +kernel

private theorem box27686_7_gram304_run : box27686_7_gram303_left.bind (run row27686Orientation.signs 30 0x61a5a2732173a6212130321061a52173a653765363529140213063203210a27352732173605240312130321087a375a3527321737032a37153714371) = box27686_7_gram304_run0 :=
  box27686_7_gram304_run0_eq

private def box27686_7_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram304_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram304_left : Option (Grid 12) := box27686_7_gram304_leftRows.map Grid.ofRows
private theorem box27686_7_gram304_left_eq : splitChild? row27686Orientation.signs box27686_7_gram304_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram304_left := by decide +kernel

private def box27686_7_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram304_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram304_right : Option (Grid 12) := box27686_7_gram304_rightRows.map Grid.ofRows
private theorem box27686_7_gram304_right_eq : splitChild? row27686Orientation.signs box27686_7_gram304_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram304_right := by decide +kernel

private def box27686_7_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram304_left.bind (run row27686Orientation.signs 32 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a58493827352732173807360528091847150314031a62198402130321087a375a384938473a27352738073507398539543914375a185715471a371537143717031))).map Grid.toRows)
private def box27686_7_gram305_run0 : Option (Grid 12) := box27686_7_gram305_run0Rows.map Grid.ofRows
private theorem box27686_7_gram305_run0_eq : (box27686_7_gram304_left.bind (run row27686Orientation.signs 32 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a58493827352732173807360528091847150314031a62198402130321087a375a384938473a27352738073507398539543914375a185715471a371537143717031)) = box27686_7_gram305_run0 := by decide +kernel

private def box27686_7_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram305_run0.bind (run row27686Orientation.signs 20 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a5))).map Grid.toRows)
private def box27686_7_gram305_run32 : Option (Grid 12) := box27686_7_gram305_run32Rows.map Grid.ofRows
private theorem box27686_7_gram305_run32_eq : (box27686_7_gram305_run0.bind (run row27686Orientation.signs 20 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a5)) = box27686_7_gram305_run32 := by decide +kernel

private theorem box27686_7_gram305_run : box27686_7_gram304_left.bind (run row27686Orientation.signs 52 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a58493827352732173807360528091847150314031a62198402130321087a375a384938473a27352738073507398539543914375a185715471a371537143717031) = box27686_7_gram305_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a58493827352732173807360528091847150314031a62198402130321087a375a384938473a27352738073507398539543914375a185715471a371537143717031 box27686_7_gram305_run0_eq (box27686_7_gram305_run32_eq)

def box27686_7_gram305 : Tree 12 := .close 52 0x869196819861862186b996b898b6826186219840961086b9849360529840914021309610321061a58493827352732173807360528091847150314031a62198402130321087a375a384938473a27352738073507398539543914375a185715471a371537143717031
private theorem box27686_7_gram305_checked : box27686_7_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram304_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram305_run (by decide +kernel)

private def box27686_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram304_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543967184715471974197314031a62186217621a9402130321061a587a375a385738473a27382732173a073914387a175a1a471a371537143717031a62121303210))).map Grid.toRows)
private def box27686_7_gram306_run0 : Option (Grid 12) := box27686_7_gram306_run0Rows.map Grid.ofRows
private theorem box27686_7_gram306_run0_eq : (box27686_7_gram304_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543967184715471974197314031a62186217621a9402130321061a587a375a385738473a27382732173a073914387a175a1a471a371537143717031a62121303210)) = box27686_7_gram306_run0 := by decide +kernel

private def box27686_7_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram306_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543))).map Grid.toRows)
private def box27686_7_gram306_run32 : Option (Grid 12) := box27686_7_gram306_run32Rows.map Grid.ofRows
private theorem box27686_7_gram306_run32_eq : (box27686_7_gram306_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543)) = box27686_7_gram306_run32 := by decide +kernel

private def box27686_7_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram306_run32.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_7_gram306_run64 : Option (Grid 12) := box27686_7_gram306_run64Rows.map Grid.ofRows
private theorem box27686_7_gram306_run64_eq : (box27686_7_gram306_run32.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_7_gram306_run64 := by decide +kernel

private theorem box27686_7_gram306_run : box27686_7_gram304_right.bind (run row27686Orientation.signs 66 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543967184715471974197314031a62186217621a9402130321061a587a375a385738473a27382732173a073914387a175a1a471a371537143717031a62121303210) = box27686_7_gram306_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543967184715471974197314031a62186217621a9402130321061a587a375a385738473a27382732173a073914387a175a1a471a371537143717031a62121303210 box27686_7_gram306_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543 box27686_7_gram306_run32_eq (box27686_7_gram306_run64_eq))

def box27686_7_gram306 : Tree 12 := .close 66 0x63b8b39898b686a563a5a6938573a953a38295628732967182619741973176216321a940984091402130321086b998b661a592a38493a273827352732173807398539543967184715471974197314031a62186217621a9402130321061a587a375a385738473a27382732173a073914387a175a1a471a371537143717031a62121303210
private theorem box27686_7_gram306_checked : box27686_7_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram304_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram306_run (by decide +kernel)

def box27686_7_gram304 : Tree 12 := .split 30 0x61a5a2732173a6212130321061a52173a653765363529140213063203210a27352732173605240312130321087a375a3527321737032a37153714371 1 7 (-76084880933175) box27686_7_gram305 box27686_7_gram306
private theorem box27686_7_gram304_checked : box27686_7_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram303_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram304_run box27686_7_gram304_left_eq box27686_7_gram304_right_eq box27686_7_gram305_checked box27686_7_gram306_checked

private def box27686_7_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram303_right.bind (run row27686Orientation.signs 23 0x61a5a2732173a6212130321061a5a2732173a65363522130632032105273217360522130321087a3527321735073))).map Grid.toRows)
private def box27686_7_gram307_run0 : Option (Grid 12) := box27686_7_gram307_run0Rows.map Grid.ofRows
private theorem box27686_7_gram307_run0_eq : (box27686_7_gram303_right.bind (run row27686Orientation.signs 23 0x61a5a2732173a6212130321061a5a2732173a65363522130632032105273217360522130321087a3527321735073)) = box27686_7_gram307_run0 := by decide +kernel

private theorem box27686_7_gram307_run : box27686_7_gram303_right.bind (run row27686Orientation.signs 23 0x61a5a2732173a6212130321061a5a2732173a65363522130632032105273217360522130321087a3527321735073) = box27686_7_gram307_run0 :=
  box27686_7_gram307_run0_eq

private def box27686_7_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram307_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram307_left : Option (Grid 12) := box27686_7_gram307_leftRows.map Grid.ofRows
private theorem box27686_7_gram307_left_eq : splitChild? row27686Orientation.signs box27686_7_gram307_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram307_left := by decide +kernel

private def box27686_7_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram307_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram307_right : Option (Grid 12) := box27686_7_gram307_rightRows.map Grid.ofRows
private theorem box27686_7_gram307_right_eq : splitChild? row27686Orientation.signs box27686_7_gram307_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram307_right := by decide +kernel

private def box27686_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram307_left.bind (run row27686Orientation.signs 32 0x8493a2732173a940984097409140321061a584938473217380735073973150314031a6219840321087a384938473a2732173a073807398539543914375a18571a4715471a371537143717031))).map Grid.toRows)
private def box27686_7_gram308_run0 : Option (Grid 12) := box27686_7_gram308_run0Rows.map Grid.ofRows
private theorem box27686_7_gram308_run0_eq : (box27686_7_gram307_left.bind (run row27686Orientation.signs 32 0x8493a2732173a940984097409140321061a584938473217380735073973150314031a6219840321087a384938473a2732173a073807398539543914375a18571a4715471a371537143717031)) = box27686_7_gram308_run0 := by decide +kernel

private def box27686_7_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram308_run0.bind (run row27686Orientation.signs 6 0x8493a2732173a94098409740))).map Grid.toRows)
private def box27686_7_gram308_run32 : Option (Grid 12) := box27686_7_gram308_run32Rows.map Grid.ofRows
private theorem box27686_7_gram308_run32_eq : (box27686_7_gram308_run0.bind (run row27686Orientation.signs 6 0x8493a2732173a94098409740)) = box27686_7_gram308_run32 := by decide +kernel

private theorem box27686_7_gram308_run : box27686_7_gram307_left.bind (run row27686Orientation.signs 38 0x8493a2732173a940984097409140321061a584938473217380735073973150314031a6219840321087a384938473a2732173a073807398539543914375a18571a4715471a371537143717031) = box27686_7_gram308_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x8493a2732173a940984097409140321061a584938473217380735073973150314031a6219840321087a384938473a2732173a073807398539543914375a18571a4715471a371537143717031 box27686_7_gram308_run0_eq (box27686_7_gram308_run32_eq)

private def box27686_7_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram308_run32 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram308_left : Option (Grid 12) := box27686_7_gram308_leftRows.map Grid.ofRows
private theorem box27686_7_gram308_left_eq : splitChild? row27686Orientation.signs box27686_7_gram308_run32 0 0 1 10 (146547105933030) false = box27686_7_gram308_left := by decide +kernel

private def box27686_7_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram308_run32 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram308_right : Option (Grid 12) := box27686_7_gram308_rightRows.map Grid.ofRows
private theorem box27686_7_gram308_right_eq : splitChild? row27686Orientation.signs box27686_7_gram308_run32 0 0 1 10 (146547105933030) true = box27686_7_gram308_right := by decide +kernel

private def box27686_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram308_left.bind (run row27686Orientation.signs 32 0x409898b696a586a5a693a9838573807395629671847153719741a341a62176216321a940984095409140321084a761a597a387a392a390a380a3a983a27352732173a073507376a287a175a154a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_7_gram309_run0 : Option (Grid 12) := box27686_7_gram309_run0Rows.map Grid.ofRows
private theorem box27686_7_gram309_run0_eq : (box27686_7_gram308_left.bind (run row27686Orientation.signs 32 0x409898b696a586a5a693a9838573807395629671847153719741a341a62176216321a940984095409140321084a761a597a387a392a390a380a3a983a27352732173a073507376a287a175a154a1a471a371a051a341a6213210)) = box27686_7_gram309_run0 := by decide +kernel

private def box27686_7_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram309_run0.bind (run row27686Orientation.signs 13 0x409898b696a586a5a693a9838573807395629671847153719741))).map Grid.toRows)
private def box27686_7_gram309_run32 : Option (Grid 12) := box27686_7_gram309_run32Rows.map Grid.ofRows
private theorem box27686_7_gram309_run32_eq : (box27686_7_gram309_run0.bind (run row27686Orientation.signs 13 0x409898b696a586a5a693a9838573807395629671847153719741)) = box27686_7_gram309_run32 := by decide +kernel

private theorem box27686_7_gram309_run : box27686_7_gram308_left.bind (run row27686Orientation.signs 45 0x409898b696a586a5a693a9838573807395629671847153719741a341a62176216321a940984095409140321084a761a597a387a392a390a380a3a983a27352732173a073507376a287a175a154a1a471a371a051a341a6213210) = box27686_7_gram309_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696a586a5a693a9838573807395629671847153719741a341a62176216321a940984095409140321084a761a597a387a392a390a380a3a983a27352732173a073507376a287a175a154a1a471a371a051a341a6213210 box27686_7_gram309_run0_eq (box27686_7_gram309_run32_eq)

def box27686_7_gram309 : Tree 12 := .close 45 0x409898b696a586a5a693a9838573807395629671847153719741a341a62176216321a940984095409140321084a761a597a387a392a390a380a3a983a27352732173a073507376a287a175a154a1a471a371a051a341a6213210
private theorem box27686_7_gram309_checked : box27686_7_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram308_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram309_run (by decide +kernel)

private def box27686_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram308_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a38493a27382735273807396718471a051a341a62186217621a940984084a761a587a3a273827321738073507376a287a175a182a1a471a371a651a051a6213210))).map Grid.toRows)
private def box27686_7_gram310_run0 : Option (Grid 12) := box27686_7_gram310_run0Rows.map Grid.ofRows
private theorem box27686_7_gram310_run0_eq : (box27686_7_gram308_right.bind (run row27686Orientation.signs 32 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a38493a27382735273807396718471a051a341a62186217621a940984084a761a587a3a273827321738073507376a287a175a182a1a471a371a651a051a6213210)) = box27686_7_gram310_run0 := by decide +kernel

private def box27686_7_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram310_run0.bind (run row27686Orientation.signs 24 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a3))).map Grid.toRows)
private def box27686_7_gram310_run32 : Option (Grid 12) := box27686_7_gram310_run32Rows.map Grid.ofRows
private theorem box27686_7_gram310_run32_eq : (box27686_7_gram310_run0.bind (run row27686Orientation.signs 24 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a3)) = box27686_7_gram310_run32 := by decide +kernel

private theorem box27686_7_gram310_run : box27686_7_gram308_right.bind (run row27686Orientation.signs 56 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a38493a27382735273807396718471a051a341a62186217621a940984084a761a587a3a273827321738073507376a287a175a182a1a471a371a651a051a6213210) = box27686_7_gram310_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a38493a27382735273807396718471a051a341a62186217621a940984084a761a587a3a273827321738073507376a287a175a182a1a471a371a651a051a6213210 box27686_7_gram310_run0_eq (box27686_7_gram310_run32_eq)

def box27686_7_gram310 : Tree 12 := .close 56 0x98b696a586a595a3a693a9838573a3829562873296718261a651632132a0a940984086b998b661a597a387a392a390a38493a27382735273807396718471a051a341a62186217621a940984084a761a587a3a273827321738073507376a287a175a182a1a471a371a651a051a6213210
private theorem box27686_7_gram310_checked : box27686_7_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram308_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram310_run (by decide +kernel)

def box27686_7_gram308 : Tree 12 := .split 38 0x8493a2732173a940984097409140321061a584938473217380735073973150314031a6219840321087a384938473a2732173a073807398539543914375a18571a4715471a371537143717031 1 10 (146547105933030) box27686_7_gram309 box27686_7_gram310
private theorem box27686_7_gram308_checked : box27686_7_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram308_run box27686_7_gram308_left_eq box27686_7_gram308_right_eq box27686_7_gram309_checked box27686_7_gram310_checked

private def box27686_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram307_right.bind (run row27686Orientation.signs 32 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a62186217621984091402130321061a584938473a27382732173807350739853954354714031a6212130321061a587a375a38573a27321737653914387a1a471a371537143717031a62121303210))).map Grid.toRows)
private def box27686_7_gram311_run0 : Option (Grid 12) := box27686_7_gram311_run0Rows.map Grid.ofRows
private theorem box27686_7_gram311_run0_eq : (box27686_7_gram307_right.bind (run row27686Orientation.signs 32 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a62186217621984091402130321061a584938473a27382732173807350739853954354714031a6212130321061a587a375a38573a27321737653914387a1a471a371537143717031a62121303210)) = box27686_7_gram311_run0 := by decide +kernel

private def box27686_7_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram311_run0.bind (run row27686Orientation.signs 32 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a621862176219840914021303210))).map Grid.toRows)
private def box27686_7_gram311_run32 : Option (Grid 12) := box27686_7_gram311_run32Rows.map Grid.ofRows
private theorem box27686_7_gram311_run32_eq : (box27686_7_gram311_run0.bind (run row27686Orientation.signs 32 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a621862176219840914021303210)) = box27686_7_gram311_run32 := by decide +kernel

private def box27686_7_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram311_run32.bind (run row27686Orientation.signs 14 0x97619741973176319160961063b996b8b39898b661a5609490a3a693))).map Grid.toRows)
private def box27686_7_gram311_run64 : Option (Grid 12) := box27686_7_gram311_run64Rows.map Grid.ofRows
private theorem box27686_7_gram311_run64_eq : (box27686_7_gram311_run32.bind (run row27686Orientation.signs 14 0x97619741973176319160961063b996b8b39898b661a5609490a3a693)) = box27686_7_gram311_run64 := by decide +kernel

private theorem box27686_7_gram311_run : box27686_7_gram307_right.bind (run row27686Orientation.signs 78 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a62186217621984091402130321061a584938473a27382732173807350739853954354714031a6212130321061a587a375a38573a27321737653914387a1a471a371537143717031a62121303210) = box27686_7_gram311_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a62186217621984091402130321061a584938473a27382732173807350739853954354714031a6212130321061a587a375a38573a27321737653914387a1a471a371537143717031a62121303210 box27686_7_gram311_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a621862176219840914021303210 box27686_7_gram311_run32_eq (box27686_7_gram311_run64_eq))

def box27686_7_gram311 : Tree 12 := .close 78 0x97619741973176319160961063b996b8b39898b661a5609490a3a693a983a073a38296716471637182618621762163216021a9402130321086b998b661a5a27382732173967182616451a0519731a62186217621984091402130321061a584938473a27382732173807350739853954354714031a6212130321061a587a375a38573a27321737653914387a1a471a371537143717031a62121303210
private theorem box27686_7_gram311_checked : box27686_7_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram307_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram311_run (by decide +kernel)

def box27686_7_gram307 : Tree 12 := .split 23 0x61a5a2732173a6212130321061a5a2732173a65363522130632032105273217360522130321087a3527321735073 1 7 (-76084880933175) box27686_7_gram308 box27686_7_gram311
private theorem box27686_7_gram307_checked : box27686_7_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram303_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram307_run box27686_7_gram307_left_eq box27686_7_gram307_right_eq box27686_7_gram308_checked box27686_7_gram311_checked

def box27686_7_gram303 : Tree 12 := .split 13 0x32102173321021735031213032102173537175a1a371a9412130 3 7 (196549327751) box27686_7_gram304 box27686_7_gram307
private theorem box27686_7_gram303_checked : box27686_7_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram303_run box27686_7_gram303_left_eq box27686_7_gram303_right_eq box27686_7_gram304_checked box27686_7_gram307_checked

def box27686_7_gram295 : Tree 12 := .split 7 0x9541327092304375a47154717031 1 10 (134803401766387) box27686_7_gram296 box27686_7_gram303
theorem box27686_7_gram295_checked : box27686_7_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram271_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram295_run box27686_7_gram295_left_eq box27686_7_gram295_right_eq box27686_7_gram296_checked box27686_7_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
