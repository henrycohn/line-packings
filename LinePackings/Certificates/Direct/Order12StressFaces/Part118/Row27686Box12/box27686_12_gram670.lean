module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram670_run : box27686_12_gram669_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram669_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram669_left

private def box27686_12_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram669_left 0 0 1 7 (-43329746641928) false).map Grid.toRows)
private def box27686_12_gram670_left : Option (Grid 12) := box27686_12_gram670_leftRows.map Grid.ofRows
private theorem box27686_12_gram670_left_eq : splitChild? row27686Orientation.signs box27686_12_gram669_left 0 0 1 7 (-43329746641928) false = box27686_12_gram670_left := by decide +kernel

private def box27686_12_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram669_left 0 0 1 7 (-43329746641928) true).map Grid.toRows)
private def box27686_12_gram670_right : Option (Grid 12) := box27686_12_gram670_rightRows.map Grid.ofRows
private theorem box27686_12_gram670_right_eq : splitChild? row27686Orientation.signs box27686_12_gram669_left 0 0 1 7 (-43329746641928) true = box27686_12_gram670_right := by decide +kernel

private def box27686_12_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram670_left.bind (run row27686Orientation.signs 24 0x71a881a7a18771848174817387a187418490981091748174978384a1a48140818490983084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_12_gram671_run0 : Option (Grid 12) := box27686_12_gram671_run0Rows.map Grid.ofRows
private theorem box27686_12_gram671_run0_eq : (box27686_12_gram670_left.bind (run row27686Orientation.signs 24 0x71a881a7a18771848174817387a187418490981091748174978384a1a48140818490983084a7807387a1a47184717031)) = box27686_12_gram671_run0 := by decide +kernel

private theorem box27686_12_gram671_run : box27686_12_gram670_left.bind (run row27686Orientation.signs 24 0x71a881a7a18771848174817387a187418490981091748174978384a1a48140818490983084a7807387a1a47184717031) = box27686_12_gram671_run0 :=
  box27686_12_gram671_run0_eq

def box27686_12_gram671 : Tree 12 := .close 24 0x71a881a7a18771848174817387a187418490981091748174978384a1a48140818490983084a7807387a1a47184717031
private theorem box27686_12_gram671_checked : box27686_12_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram671_run (by decide +kernel)

private theorem box27686_12_gram672_run : box27686_12_gram670_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram670_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram670_right

private def box27686_12_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram670_right 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram672_left : Option (Grid 12) := box27686_12_gram672_leftRows.map Grid.ofRows
private theorem box27686_12_gram672_left_eq : splitChild? row27686Orientation.signs box27686_12_gram670_right 0 0 1 10 (43329746641927) false = box27686_12_gram672_left := by decide +kernel

private def box27686_12_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram670_right 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram672_right : Option (Grid 12) := box27686_12_gram672_rightRows.map Grid.ofRows
private theorem box27686_12_gram672_right_eq : splitChild? row27686Orientation.signs box27686_12_gram670_right 0 0 1 10 (43329746641927) true = box27686_12_gram672_right := by decide +kernel

private def box27686_12_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram672_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_12_gram673_run0 : Option (Grid 12) := box27686_12_gram673_run0Rows.map Grid.ofRows
private theorem box27686_12_gram673_run0_eq : (box27686_12_gram672_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_12_gram673_run0 := by decide +kernel

private theorem box27686_12_gram673_run : box27686_12_gram672_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_12_gram673_run0 :=
  box27686_12_gram673_run0_eq

private def box27686_12_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram673_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram673_left : Option (Grid 12) := box27686_12_gram673_leftRows.map Grid.ofRows
private theorem box27686_12_gram673_left_eq : splitChild? row27686Orientation.signs box27686_12_gram673_run0 0 0 3 7 (74256626509560) false = box27686_12_gram673_left := by decide +kernel

private def box27686_12_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram673_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram673_right : Option (Grid 12) := box27686_12_gram673_rightRows.map Grid.ofRows
private theorem box27686_12_gram673_right_eq : splitChild? row27686Orientation.signs box27686_12_gram673_run0 0 0 3 7 (74256626509560) true = box27686_12_gram673_right := by decide +kernel

private def box27686_12_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram673_left.bind (run row27686Orientation.signs 25 0x637284902130321076536372408184909830213032102130321084a7817321738073765387a1213063203210817321737031))).map Grid.toRows)
private def box27686_12_gram674_run0 : Option (Grid 12) := box27686_12_gram674_run0Rows.map Grid.ofRows
private theorem box27686_12_gram674_run0_eq : (box27686_12_gram673_left.bind (run row27686Orientation.signs 25 0x637284902130321076536372408184909830213032102130321084a7817321738073765387a1213063203210817321737031)) = box27686_12_gram674_run0 := by decide +kernel

private theorem box27686_12_gram674_run : box27686_12_gram673_left.bind (run row27686Orientation.signs 25 0x637284902130321076536372408184909830213032102130321084a7817321738073765387a1213063203210817321737031) = box27686_12_gram674_run0 :=
  box27686_12_gram674_run0_eq

private def box27686_12_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram674_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram674_left : Option (Grid 12) := box27686_12_gram674_leftRows.map Grid.ofRows
private theorem box27686_12_gram674_left_eq : splitChild? row27686Orientation.signs box27686_12_gram674_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram674_left := by decide +kernel

private def box27686_12_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram674_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram674_right : Option (Grid 12) := box27686_12_gram674_rightRows.map Grid.ofRows
private theorem box27686_12_gram674_right_eq : splitChild? row27686Orientation.signs box27686_12_gram674_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram674_right := by decide +kernel

private def box27686_12_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram674_left.bind (run row27686Orientation.signs 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_12_gram675_run0 : Option (Grid 12) := box27686_12_gram675_run0Rows.map Grid.ofRows
private theorem box27686_12_gram675_run0_eq : (box27686_12_gram674_left.bind (run row27686Orientation.signs 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031)) = box27686_12_gram675_run0 := by decide +kernel

private theorem box27686_12_gram675_run : box27686_12_gram674_left.bind (run row27686Orientation.signs 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031) = box27686_12_gram675_run0 :=
  box27686_12_gram675_run0_eq

def box27686_12_gram675 : Tree 12 := .close 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031
private theorem box27686_12_gram675_checked : box27686_12_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram675_run (by decide +kernel)

private def box27686_12_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram674_right.bind (run row27686Orientation.signs 32 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073a6536372607287a184a1408154715371854184909840864021303210b3a864a5817321738073a6537653607287a175a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_12_gram676_run0 : Option (Grid 12) := box27686_12_gram676_run0Rows.map Grid.ofRows
private theorem box27686_12_gram676_run0_eq : (box27686_12_gram674_right.bind (run row27686Orientation.signs 32 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073a6536372607287a184a1408154715371854184909840864021303210b3a864a5817321738073a6537653607287a175a184a1a4715471a3715371407175417031)) = box27686_12_gram676_run0 := by decide +kernel

private def box27686_12_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram676_run0.bind (run row27686Orientation.signs 23 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073))).map Grid.toRows)
private def box27686_12_gram676_run32 : Option (Grid 12) := box27686_12_gram676_run32Rows.map Grid.ofRows
private theorem box27686_12_gram676_run32_eq : (box27686_12_gram676_run0.bind (run row27686Orientation.signs 23 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073)) = box27686_12_gram676_run32 := by decide +kernel

private theorem box27686_12_gram676_run : box27686_12_gram674_right.bind (run row27686Orientation.signs 55 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073a6536372607287a184a1408154715371854184909840864021303210b3a864a5817321738073a6537653607287a175a184a1a4715471a3715371407175417031) = box27686_12_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073a6536372607287a184a1408154715371854184909840864021303210b3a864a5817321738073a6537653607287a175a184a1a4715471a3715371407175417031 box27686_12_gram676_run0_eq (box27686_12_gram676_run32_eq)

def box27686_12_gram676 : Tree 12 := .close 55 0x82b686738273b2536372763232106387b5865286857382736372763287a186402130321063a864a5527381738073a6536372607287a184a1408154715371854184909840864021303210b3a864a5817321738073a6537653607287a175a184a1a4715471a3715371407175417031
private theorem box27686_12_gram676_checked : box27686_12_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram676_run (by decide +kernel)

def box27686_12_gram674 : Tree 12 := .split 25 0x637284902130321076536372408184909830213032102130321084a7817321738073765387a1213063203210817321737031 1 7 (-31696927363953) box27686_12_gram675 box27686_12_gram676
private theorem box27686_12_gram674_checked : box27686_12_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram674_run box27686_12_gram674_left_eq box27686_12_gram674_right_eq box27686_12_gram675_checked box27686_12_gram676_checked

private def box27686_12_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram673_right.bind (run row27686Orientation.signs 10 0x8490983084a7807387a18173637287a132707031))).map Grid.toRows)
private def box27686_12_gram677_run0 : Option (Grid 12) := box27686_12_gram677_run0Rows.map Grid.ofRows
private theorem box27686_12_gram677_run0_eq : (box27686_12_gram673_right.bind (run row27686Orientation.signs 10 0x8490983084a7807387a18173637287a132707031)) = box27686_12_gram677_run0 := by decide +kernel

private theorem box27686_12_gram677_run : box27686_12_gram673_right.bind (run row27686Orientation.signs 10 0x8490983084a7807387a18173637287a132707031) = box27686_12_gram677_run0 :=
  box27686_12_gram677_run0_eq

private def box27686_12_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram677_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram677_left : Option (Grid 12) := box27686_12_gram677_leftRows.map Grid.ofRows
private theorem box27686_12_gram677_left_eq : splitChild? row27686Orientation.signs box27686_12_gram677_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram677_left := by decide +kernel

private def box27686_12_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram677_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram677_right : Option (Grid 12) := box27686_12_gram677_rightRows.map Grid.ofRows
private theorem box27686_12_gram677_right_eq : splitChild? row27686Orientation.signs box27686_12_gram677_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram677_right := by decide +kernel

private def box27686_12_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram677_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984081748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_12_gram678_run0 : Option (Grid 12) := box27686_12_gram678_run0Rows.map Grid.ofRows
private theorem box27686_12_gram678_run0_eq : (box27686_12_gram677_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984081748173807387a184a1a4717031)) = box27686_12_gram678_run0 := by decide +kernel

private theorem box27686_12_gram678_run : box27686_12_gram677_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984081748173807387a184a1a4717031) = box27686_12_gram678_run0 :=
  box27686_12_gram678_run0_eq

def box27686_12_gram678 : Tree 12 := .close 12 0x8174817387a18490984081748173807387a184a1a4717031
private theorem box27686_12_gram678_checked : box27686_12_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram678_run (by decide +kernel)

private def box27686_12_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram677_right.bind (run row27686Orientation.signs 32 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a6536372607284a1408186402130321064a581738073a65376536372607287a184a15471537175418490327021303210b3a881732173765375a1a471a37140717031))).map Grid.toRows)
private def box27686_12_gram679_run0 : Option (Grid 12) := box27686_12_gram679_run0Rows.map Grid.ofRows
private theorem box27686_12_gram679_run0_eq : (box27686_12_gram677_right.bind (run row27686Orientation.signs 32 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a6536372607284a1408186402130321064a581738073a65376536372607287a184a15471537175418490327021303210b3a881732173765375a1a471a37140717031)) = box27686_12_gram679_run0 := by decide +kernel

private def box27686_12_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram679_run0.bind (run row27686Orientation.signs 27 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a653))).map Grid.toRows)
private def box27686_12_gram679_run32 : Option (Grid 12) := box27686_12_gram679_run32Rows.map Grid.ofRows
private theorem box27686_12_gram679_run32_eq : (box27686_12_gram679_run0.bind (run row27686Orientation.signs 27 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a653)) = box27686_12_gram679_run32 := by decide +kernel

private theorem box27686_12_gram679_run : box27686_12_gram677_right.bind (run row27686Orientation.signs 59 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a6536372607284a1408186402130321064a581738073a65376536372607287a184a15471537175418490327021303210b3a881732173765375a1a471a37140717031) = box27686_12_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a6536372607284a1408186402130321064a581738073a65376536372607287a184a15471537175418490327021303210b3a881732173765375a1a471a37140717031 box27686_12_gram679_run0_eq (box27686_12_gram679_run32_eq)

def box27686_12_gram679 : Tree 12 := .close 59 0x32103287218782b68673b253763287a16370321063876087b5865286607276328541849086402130321063a864a5857382735273a6536372607284a1408186402130321064a581738073a65376536372607287a184a15471537175418490327021303210b3a881732173765375a1a471a37140717031
private theorem box27686_12_gram679_checked : box27686_12_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram677_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram679_run (by decide +kernel)

def box27686_12_gram677 : Tree 12 := .split 10 0x8490983084a7807387a18173637287a132707031 1 7 (-31696927363953) box27686_12_gram678 box27686_12_gram679
private theorem box27686_12_gram677_checked : box27686_12_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram677_run box27686_12_gram677_left_eq box27686_12_gram677_right_eq box27686_12_gram678_checked box27686_12_gram679_checked

def box27686_12_gram673 : Tree 12 := .split 2 0x75a1a471 3 7 (74256626509560) box27686_12_gram674 box27686_12_gram677
private theorem box27686_12_gram673_checked : box27686_12_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram673_run box27686_12_gram673_left_eq box27686_12_gram673_right_eq box27686_12_gram674_checked box27686_12_gram677_checked

private theorem box27686_12_gram680_run : box27686_12_gram672_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram672_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram672_right

private def box27686_12_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram672_right 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram680_left : Option (Grid 12) := box27686_12_gram680_leftRows.map Grid.ofRows
private theorem box27686_12_gram680_left_eq : splitChild? row27686Orientation.signs box27686_12_gram672_right 0 0 3 7 (74256626509560) false = box27686_12_gram680_left := by decide +kernel

private def box27686_12_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram672_right 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram680_right : Option (Grid 12) := box27686_12_gram680_rightRows.map Grid.ofRows
private theorem box27686_12_gram680_right_eq : splitChild? row27686Orientation.signs box27686_12_gram672_right 0 0 3 7 (74256626509560) true = box27686_12_gram680_right := by decide +kernel

private def box27686_12_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram680_left.bind (run row27686Orientation.signs 22 0x6372765363722130321076536372213032109783765363729830213032102173807387a13210817321737031))).map Grid.toRows)
private def box27686_12_gram681_run0 : Option (Grid 12) := box27686_12_gram681_run0Rows.map Grid.ofRows
private theorem box27686_12_gram681_run0_eq : (box27686_12_gram680_left.bind (run row27686Orientation.signs 22 0x6372765363722130321076536372213032109783765363729830213032102173807387a13210817321737031)) = box27686_12_gram681_run0 := by decide +kernel

private theorem box27686_12_gram681_run : box27686_12_gram680_left.bind (run row27686Orientation.signs 22 0x6372765363722130321076536372213032109783765363729830213032102173807387a13210817321737031) = box27686_12_gram681_run0 :=
  box27686_12_gram681_run0_eq

private def box27686_12_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram681_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram681_left : Option (Grid 12) := box27686_12_gram681_leftRows.map Grid.ofRows
private theorem box27686_12_gram681_left_eq : splitChild? row27686Orientation.signs box27686_12_gram681_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram681_left := by decide +kernel

private def box27686_12_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram681_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram681_right : Option (Grid 12) := box27686_12_gram681_rightRows.map Grid.ofRows
private theorem box27686_12_gram681_right_eq : splitChild? row27686Orientation.signs box27686_12_gram681_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram681_right := by decide +kernel

private def box27686_12_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram681_left.bind (run row27686Orientation.signs 17 0x917497839183817387a1879198719731917481939783817387a19871917491738173))).map Grid.toRows)
private def box27686_12_gram682_run0 : Option (Grid 12) := box27686_12_gram682_run0Rows.map Grid.ofRows
private theorem box27686_12_gram682_run0_eq : (box27686_12_gram681_left.bind (run row27686Orientation.signs 17 0x917497839183817387a1879198719731917481939783817387a19871917491738173)) = box27686_12_gram682_run0 := by decide +kernel

private theorem box27686_12_gram682_run : box27686_12_gram681_left.bind (run row27686Orientation.signs 17 0x917497839183817387a1879198719731917481939783817387a19871917491738173) = box27686_12_gram682_run0 :=
  box27686_12_gram682_run0_eq

def box27686_12_gram682 : Tree 12 := .close 17 0x917497839183817387a1879198719731917481939783817387a19871917491738173
private theorem box27686_12_gram682_checked : box27686_12_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram682_run (by decide +kernel)

private def box27686_12_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram681_right.bind (run row27686Orientation.signs 24 0x635232105273213032102130321085732130321021303210213063203210607253712130321081732173765375a17031))).map Grid.toRows)
private def box27686_12_gram683_run0 : Option (Grid 12) := box27686_12_gram683_run0Rows.map Grid.ofRows
private theorem box27686_12_gram683_run0_eq : (box27686_12_gram681_right.bind (run row27686Orientation.signs 24 0x635232105273213032102130321085732130321021303210213063203210607253712130321081732173765375a17031)) = box27686_12_gram683_run0 := by decide +kernel

private theorem box27686_12_gram683_run : box27686_12_gram681_right.bind (run row27686Orientation.signs 24 0x635232105273213032102130321085732130321021303210213063203210607253712130321081732173765375a17031) = box27686_12_gram683_run0 :=
  box27686_12_gram683_run0_eq

private def box27686_12_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram683_run0 0 0 1 10 (54962565919902) false).map Grid.toRows)
private def box27686_12_gram683_left : Option (Grid 12) := box27686_12_gram683_leftRows.map Grid.ofRows
private theorem box27686_12_gram683_left_eq : splitChild? row27686Orientation.signs box27686_12_gram683_run0 0 0 1 10 (54962565919902) false = box27686_12_gram683_left := by decide +kernel

private def box27686_12_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram683_run0 0 0 1 10 (54962565919902) true).map Grid.toRows)
private def box27686_12_gram683_right : Option (Grid 12) := box27686_12_gram683_rightRows.map Grid.ofRows
private theorem box27686_12_gram683_right_eq : splitChild? row27686Orientation.signs box27686_12_gram683_run0 0 0 1 10 (54962565919902) true = box27686_12_gram683_right := by decide +kernel

private def box27686_12_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram683_left.bind (run row27686Orientation.signs 20 0x2186867561758265867382735273763263a886a561a5a6858573a653635287a185a175a152a1a371))).map Grid.toRows)
private def box27686_12_gram684_run0 : Option (Grid 12) := box27686_12_gram684_run0Rows.map Grid.ofRows
private theorem box27686_12_gram684_run0_eq : (box27686_12_gram683_left.bind (run row27686Orientation.signs 20 0x2186867561758265867382735273763263a886a561a5a6858573a653635287a185a175a152a1a371)) = box27686_12_gram684_run0 := by decide +kernel

private theorem box27686_12_gram684_run : box27686_12_gram683_left.bind (run row27686Orientation.signs 20 0x2186867561758265867382735273763263a886a561a5a6858573a653635287a185a175a152a1a371) = box27686_12_gram684_run0 :=
  box27686_12_gram684_run0_eq

def box27686_12_gram684 : Tree 12 := .close 20 0x2186867561758265867382735273763263a886a561a5a6858573a653635287a185a175a152a1a371
private theorem box27686_12_gram684_checked : box27686_12_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram683_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram684_run (by decide +kernel)

private def box27686_12_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram683_right.bind (run row27686Orientation.signs 18 0x2186867561756182763263a886a5a68582658573827352738173a65387a185a175a1a371))).map Grid.toRows)
private def box27686_12_gram685_run0 : Option (Grid 12) := box27686_12_gram685_run0Rows.map Grid.ofRows
private theorem box27686_12_gram685_run0_eq : (box27686_12_gram683_right.bind (run row27686Orientation.signs 18 0x2186867561756182763263a886a5a68582658573827352738173a65387a185a175a1a371)) = box27686_12_gram685_run0 := by decide +kernel

private theorem box27686_12_gram685_run : box27686_12_gram683_right.bind (run row27686Orientation.signs 18 0x2186867561756182763263a886a5a68582658573827352738173a65387a185a175a1a371) = box27686_12_gram685_run0 :=
  box27686_12_gram685_run0_eq

def box27686_12_gram685 : Tree 12 := .close 18 0x2186867561756182763263a886a5a68582658573827352738173a65387a185a175a1a371
private theorem box27686_12_gram685_checked : box27686_12_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram683_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram685_run (by decide +kernel)

def box27686_12_gram683 : Tree 12 := .split 24 0x635232105273213032102130321085732130321021303210213063203210607253712130321081732173765375a17031 1 10 (54962565919902) box27686_12_gram684 box27686_12_gram685
private theorem box27686_12_gram683_checked : box27686_12_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram681_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram683_run box27686_12_gram683_left_eq box27686_12_gram683_right_eq box27686_12_gram684_checked box27686_12_gram685_checked

def box27686_12_gram681 : Tree 12 := .split 22 0x6372765363722130321076536372213032109783765363729830213032102173807387a13210817321737031 1 7 (-31696927363953) box27686_12_gram682 box27686_12_gram683
private theorem box27686_12_gram681_checked : box27686_12_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram681_run box27686_12_gram681_left_eq box27686_12_gram681_right_eq box27686_12_gram682_checked box27686_12_gram683_checked

private def box27686_12_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram680_right.bind (run row27686Orientation.signs 5 0x97833270983080737031))).map Grid.toRows)
private def box27686_12_gram686_run0 : Option (Grid 12) := box27686_12_gram686_run0Rows.map Grid.ofRows
private theorem box27686_12_gram686_run0_eq : (box27686_12_gram680_right.bind (run row27686Orientation.signs 5 0x97833270983080737031)) = box27686_12_gram686_run0 := by decide +kernel

private theorem box27686_12_gram686_run : box27686_12_gram680_right.bind (run row27686Orientation.signs 5 0x97833270983080737031) = box27686_12_gram686_run0 :=
  box27686_12_gram686_run0_eq

private def box27686_12_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram686_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram686_left : Option (Grid 12) := box27686_12_gram686_leftRows.map Grid.ofRows
private theorem box27686_12_gram686_left_eq : splitChild? row27686Orientation.signs box27686_12_gram686_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram686_left := by decide +kernel

private def box27686_12_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram686_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram686_right : Option (Grid 12) := box27686_12_gram686_rightRows.map Grid.ofRows
private theorem box27686_12_gram686_right_eq : splitChild? row27686Orientation.signs box27686_12_gram686_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram686_right := by decide +kernel

private def box27686_12_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram686_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1819391839871973191749173817387a1))).map Grid.toRows)
private def box27686_12_gram687_run0 : Option (Grid 12) := box27686_12_gram687_run0Rows.map Grid.ofRows
private theorem box27686_12_gram687_run0_eq : (box27686_12_gram686_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1819391839871973191749173817387a1)) = box27686_12_gram687_run0 := by decide +kernel

private theorem box27686_12_gram687_run : box27686_12_gram686_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1819391839871973191749173817387a1) = box27686_12_gram687_run0 :=
  box27686_12_gram687_run0_eq

def box27686_12_gram687 : Tree 12 := .close 13 0x917497839183817387a1819391839871973191749173817387a1
private theorem box27686_12_gram687_checked : box27686_12_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram686_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram687_run (by decide +kernel)

private def box27686_12_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram686_right.bind (run row27686Orientation.signs 18 0x321081737653637287a18571213032107653537121306320321081732173607275a17031))).map Grid.toRows)
private def box27686_12_gram688_run0 : Option (Grid 12) := box27686_12_gram688_run0Rows.map Grid.ofRows
private theorem box27686_12_gram688_run0_eq : (box27686_12_gram686_right.bind (run row27686Orientation.signs 18 0x321081737653637287a18571213032107653537121306320321081732173607275a17031)) = box27686_12_gram688_run0 := by decide +kernel

private theorem box27686_12_gram688_run : box27686_12_gram686_right.bind (run row27686Orientation.signs 18 0x321081737653637287a18571213032107653537121306320321081732173607275a17031) = box27686_12_gram688_run0 :=
  box27686_12_gram688_run0_eq

private def box27686_12_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram688_run0 0 0 1 10 (54962565919902) false).map Grid.toRows)
private def box27686_12_gram688_left : Option (Grid 12) := box27686_12_gram688_leftRows.map Grid.ofRows
private theorem box27686_12_gram688_left_eq : splitChild? row27686Orientation.signs box27686_12_gram688_run0 0 0 1 10 (54962565919902) false = box27686_12_gram688_left := by decide +kernel

private def box27686_12_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram688_run0 0 0 1 10 (54962565919902) true).map Grid.toRows)
private def box27686_12_gram688_right : Option (Grid 12) := box27686_12_gram688_rightRows.map Grid.ofRows
private theorem box27686_12_gram688_right_eq : splitChild? row27686Orientation.signs box27686_12_gram688_run0 0 0 1 10 (54962565919902) true = box27686_12_gram688_right := by decide +kernel

private def box27686_12_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram688_left.bind (run row27686Orientation.signs 32 0x98b68673965376536352763296b8638752868265957497838673827363527632984063a8a6858673857352738073a6537653635287a185a184a1637153718490632061a5a685847595a3a9838573847352738173607287a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram689_run0 : Option (Grid 12) := box27686_12_gram689_run0Rows.map Grid.ofRows
private theorem box27686_12_gram689_run0_eq : (box27686_12_gram688_left.bind (run row27686Orientation.signs 32 0x98b68673965376536352763296b8638752868265957497838673827363527632984063a8a6858673857352738073a6537653635287a185a184a1637153718490632061a5a685847595a3a9838573847352738173607287a185a175a154a1a471a371)) = box27686_12_gram689_run0 := by decide +kernel

private def box27686_12_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram689_run0.bind (run row27686Orientation.signs 17 0x98b68673965376536352763296b86387528682659574978386738273635276329840))).map Grid.toRows)
private def box27686_12_gram689_run32 : Option (Grid 12) := box27686_12_gram689_run32Rows.map Grid.ofRows
private theorem box27686_12_gram689_run32_eq : (box27686_12_gram689_run0.bind (run row27686Orientation.signs 17 0x98b68673965376536352763296b86387528682659574978386738273635276329840)) = box27686_12_gram689_run32 := by decide +kernel

private theorem box27686_12_gram689_run : box27686_12_gram688_left.bind (run row27686Orientation.signs 49 0x98b68673965376536352763296b8638752868265957497838673827363527632984063a8a6858673857352738073a6537653635287a185a184a1637153718490632061a5a685847595a3a9838573847352738173607287a185a175a154a1a471a371) = box27686_12_gram689_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b68673965376536352763296b8638752868265957497838673827363527632984063a8a6858673857352738073a6537653635287a185a184a1637153718490632061a5a685847595a3a9838573847352738173607287a185a175a154a1a471a371 box27686_12_gram689_run0_eq (box27686_12_gram689_run32_eq)

def box27686_12_gram689 : Tree 12 := .close 49 0x98b68673965376536352763296b8638752868265957497838673827363527632984063a8a6858673857352738073a6537653635287a185a184a1637153718490632061a5a685847595a3a9838573847352738173607287a185a175a154a1a471a371
private theorem box27686_12_gram689_checked : box27686_12_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram688_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram689_run (by decide +kernel)

private def box27686_12_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram688_right.bind (run row27686Orientation.signs 24 0x7062768160816187617580736073763287a163a886a5a68585738173a653635287a185a153715273817387a175a1a371))).map Grid.toRows)
private def box27686_12_gram690_run0 : Option (Grid 12) := box27686_12_gram690_run0Rows.map Grid.ofRows
private theorem box27686_12_gram690_run0_eq : (box27686_12_gram688_right.bind (run row27686Orientation.signs 24 0x7062768160816187617580736073763287a163a886a5a68585738173a653635287a185a153715273817387a175a1a371)) = box27686_12_gram690_run0 := by decide +kernel

private theorem box27686_12_gram690_run : box27686_12_gram688_right.bind (run row27686Orientation.signs 24 0x7062768160816187617580736073763287a163a886a5a68585738173a653635287a185a153715273817387a175a1a371) = box27686_12_gram690_run0 :=
  box27686_12_gram690_run0_eq

def box27686_12_gram690 : Tree 12 := .close 24 0x7062768160816187617580736073763287a163a886a5a68585738173a653635287a185a153715273817387a175a1a371
private theorem box27686_12_gram690_checked : box27686_12_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram690_run (by decide +kernel)

def box27686_12_gram688 : Tree 12 := .split 18 0x321081737653637287a18571213032107653537121306320321081732173607275a17031 1 10 (54962565919902) box27686_12_gram689 box27686_12_gram690
private theorem box27686_12_gram688_checked : box27686_12_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram686_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram688_run box27686_12_gram688_left_eq box27686_12_gram688_right_eq box27686_12_gram689_checked box27686_12_gram690_checked

def box27686_12_gram686 : Tree 12 := .split 5 0x97833270983080737031 1 7 (-31696927363953) box27686_12_gram687 box27686_12_gram688
private theorem box27686_12_gram686_checked : box27686_12_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram686_run box27686_12_gram686_left_eq box27686_12_gram686_right_eq box27686_12_gram687_checked box27686_12_gram688_checked

def box27686_12_gram680 : Tree 12 := .split 0 0x0 3 7 (74256626509560) box27686_12_gram681 box27686_12_gram686
private theorem box27686_12_gram680_checked : box27686_12_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram680_run box27686_12_gram680_left_eq box27686_12_gram680_right_eq box27686_12_gram681_checked box27686_12_gram686_checked

def box27686_12_gram672 : Tree 12 := .split 0 0x0 1 10 (43329746641927) box27686_12_gram673 box27686_12_gram680
private theorem box27686_12_gram672_checked : box27686_12_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram670_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram672_run box27686_12_gram672_left_eq box27686_12_gram672_right_eq box27686_12_gram673_checked box27686_12_gram680_checked

def box27686_12_gram670 : Tree 12 := .split 0 0x0 1 7 (-43329746641928) box27686_12_gram671 box27686_12_gram672
theorem box27686_12_gram670_checked : box27686_12_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram669_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram670_run box27686_12_gram670_left_eq box27686_12_gram670_right_eq box27686_12_gram671_checked box27686_12_gram672_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
