module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27014_7_start : Option (Grid 12) := box27014_7_startRows.map Grid.ofRows
private theorem box27014_7_start_eq : (some (angleStart row27014Pattern row27014Cuts (206373934487043, 206743370393976))) = box27014_7_start := by decide +kernel

private def box27014_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_start.bind (run row27014Orientation.signs 9 0x215092b7b287615260528531502132802150))).map Grid.toRows)
private def box27014_7_gram0_run0 : Option (Grid 12) := box27014_7_gram0_run0Rows.map Grid.ofRows
private theorem box27014_7_gram0_run0_eq : (box27014_7_start.bind (run row27014Orientation.signs 9 0x215092b7b287615260528531502132802150)) = box27014_7_gram0_run0 := by decide +kernel

private theorem box27014_7_gram0_run : box27014_7_start.bind (run row27014Orientation.signs 9 0x215092b7b287615260528531502132802150) = box27014_7_gram0_run0 :=
  box27014_7_gram0_run0_eq

private def box27014_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram0_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box27014_7_gram0_left : Option (Grid 12) := box27014_7_gram0_leftRows.map Grid.ofRows
private theorem box27014_7_gram0_left_eq : splitChild? row27014Orientation.signs box27014_7_gram0_run0 0 0 4 6 (-113944985933378) false = box27014_7_gram0_left := by decide +kernel

private def box27014_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram0_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box27014_7_gram0_right : Option (Grid 12) := box27014_7_gram0_rightRows.map Grid.ofRows
private theorem box27014_7_gram0_right_eq : splitChild? row27014Orientation.signs box27014_7_gram0_run0 0 0 4 6 (-113944985933378) true = box27014_7_gram0_right := by decide +kernel

private theorem box27014_7_gram1_run : box27014_7_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_7_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_7_gram0_left

private def box27014_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram0_left 0 0 0 6 (115155474970945) false).map Grid.toRows)
private def box27014_7_gram1_left : Option (Grid 12) := box27014_7_gram1_leftRows.map Grid.ofRows
private theorem box27014_7_gram1_left_eq : splitChild? row27014Orientation.signs box27014_7_gram0_left 0 0 0 6 (115155474970945) false = box27014_7_gram1_left := by decide +kernel

private def box27014_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram0_left 0 0 0 6 (115155474970945) true).map Grid.toRows)
private def box27014_7_gram1_right : Option (Grid 12) := box27014_7_gram1_rightRows.map Grid.ofRows
private theorem box27014_7_gram1_right_eq : splitChild? row27014Orientation.signs box27014_7_gram0_left 0 0 0 6 (115155474970945) true = box27014_7_gram1_right := by decide +kernel

private theorem box27014_7_gram2_run : box27014_7_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_7_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_7_gram1_left

private def box27014_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram1_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27014_7_gram2_left : Option (Grid 12) := box27014_7_gram2_leftRows.map Grid.ofRows
private theorem box27014_7_gram2_left_eq : splitChild? row27014Orientation.signs box27014_7_gram1_left 0 0 4 6 (-160344178163677) false = box27014_7_gram2_left := by decide +kernel

private def box27014_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram1_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27014_7_gram2_right : Option (Grid 12) := box27014_7_gram2_rightRows.map Grid.ofRows
private theorem box27014_7_gram2_right_eq : splitChild? row27014Orientation.signs box27014_7_gram1_left 0 0 4 6 (-160344178163677) true = box27014_7_gram2_right := by decide +kernel

private def box27014_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram2_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_7_gram3_run0 : Option (Grid 12) := box27014_7_gram3_run0Rows.map Grid.ofRows
private theorem box27014_7_gram3_run0_eq : (box27014_7_gram2_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_7_gram3_run0 := by decide +kernel

private theorem box27014_7_gram3_run : box27014_7_gram2_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_7_gram3_run0 :=
  box27014_7_gram3_run0_eq

private def box27014_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram3_run0 0 0 0 6 (70118228610379) false).map Grid.toRows)
private def box27014_7_gram3_left : Option (Grid 12) := box27014_7_gram3_leftRows.map Grid.ofRows
private theorem box27014_7_gram3_left_eq : splitChild? row27014Orientation.signs box27014_7_gram3_run0 0 0 0 6 (70118228610379) false = box27014_7_gram3_left := by decide +kernel

private def box27014_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram3_run0 0 0 0 6 (70118228610379) true).map Grid.toRows)
private def box27014_7_gram3_right : Option (Grid 12) := box27014_7_gram3_rightRows.map Grid.ofRows
private theorem box27014_7_gram3_right_eq : splitChild? row27014Orientation.signs box27014_7_gram3_run0 0 0 0 6 (70118228610379) true = box27014_7_gram3_right := by decide +kernel

private def box27014_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140))).map Grid.toRows)
private def box27014_7_gram4_run0 : Option (Grid 12) := box27014_7_gram4_run0Rows.map Grid.ofRows
private theorem box27014_7_gram4_run0_eq : (box27014_7_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140)) = box27014_7_gram4_run0 := by decide +kernel

private theorem box27014_7_gram4_run : box27014_7_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140) = box27014_7_gram4_run0 :=
  box27014_7_gram4_run0_eq

private def box27014_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram4_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27014_7_gram4_left : Option (Grid 12) := box27014_7_gram4_leftRows.map Grid.ofRows
private theorem box27014_7_gram4_left_eq : splitChild? row27014Orientation.signs box27014_7_gram4_run0 0 0 4 6 (-183543774278827) false = box27014_7_gram4_left := by decide +kernel

private def box27014_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram4_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27014_7_gram4_right : Option (Grid 12) := box27014_7_gram4_rightRows.map Grid.ofRows
private theorem box27014_7_gram4_right_eq : splitChild? row27014Orientation.signs box27014_7_gram4_run0 0 0 4 6 (-183543774278827) true = box27014_7_gram4_right := by decide +kernel

private def box27014_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_7_gram5_run0 : Option (Grid 12) := box27014_7_gram5_run0Rows.map Grid.ofRows
private theorem box27014_7_gram5_run0_eq : (box27014_7_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_7_gram5_run0 := by decide +kernel

private theorem box27014_7_gram5_run : box27014_7_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_7_gram5_run0 :=
  box27014_7_gram5_run0_eq

def box27014_7_gram5 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_7_gram5_checked : box27014_7_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram5_run (by decide +kernel)

private def box27014_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_7_gram6_run0 : Option (Grid 12) := box27014_7_gram6_run0Rows.map Grid.ofRows
private theorem box27014_7_gram6_run0_eq : (box27014_7_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_7_gram6_run0 := by decide +kernel

private theorem box27014_7_gram6_run : box27014_7_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_7_gram6_run0 :=
  box27014_7_gram6_run0_eq

def box27014_7_gram6 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_7_gram6_checked : box27014_7_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram6_run (by decide +kernel)

def box27014_7_gram4 : Tree 12 := .split 3 0x631090626140 4 6 (-183543774278827) box27014_7_gram5 box27014_7_gram6
private theorem box27014_7_gram4_checked : box27014_7_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram4_run box27014_7_gram4_left_eq box27014_7_gram4_right_eq box27014_7_gram5_checked box27014_7_gram6_checked

private def box27014_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram3_right.bind (run row27014Orientation.signs 3 0x906280616140))).map Grid.toRows)
private def box27014_7_gram7_run0 : Option (Grid 12) := box27014_7_gram7_run0Rows.map Grid.ofRows
private theorem box27014_7_gram7_run0_eq : (box27014_7_gram3_right.bind (run row27014Orientation.signs 3 0x906280616140)) = box27014_7_gram7_run0 := by decide +kernel

private theorem box27014_7_gram7_run : box27014_7_gram3_right.bind (run row27014Orientation.signs 3 0x906280616140) = box27014_7_gram7_run0 :=
  box27014_7_gram7_run0_eq

private def box27014_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram7_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27014_7_gram7_left : Option (Grid 12) := box27014_7_gram7_leftRows.map Grid.ofRows
private theorem box27014_7_gram7_left_eq : splitChild? row27014Orientation.signs box27014_7_gram7_run0 0 0 4 6 (-183543774278827) false = box27014_7_gram7_left := by decide +kernel

private def box27014_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram7_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27014_7_gram7_right : Option (Grid 12) := box27014_7_gram7_rightRows.map Grid.ofRows
private theorem box27014_7_gram7_right_eq : splitChild? row27014Orientation.signs box27014_7_gram7_run0 0 0 4 6 (-183543774278827) true = box27014_7_gram7_right := by decide +kernel

private def box27014_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram7_left.bind (run row27014Orientation.signs 16 0x6094906490629031913092539143904391809086986493648043634084966394))).map Grid.toRows)
private def box27014_7_gram8_run0 : Option (Grid 12) := box27014_7_gram8_run0Rows.map Grid.ofRows
private theorem box27014_7_gram8_run0_eq : (box27014_7_gram7_left.bind (run row27014Orientation.signs 16 0x6094906490629031913092539143904391809086986493648043634084966394)) = box27014_7_gram8_run0 := by decide +kernel

private theorem box27014_7_gram8_run : box27014_7_gram7_left.bind (run row27014Orientation.signs 16 0x6094906490629031913092539143904391809086986493648043634084966394) = box27014_7_gram8_run0 :=
  box27014_7_gram8_run0_eq

def box27014_7_gram8 : Tree 12 := .close 16 0x6094906490629031913092539143904391809086986493648043634084966394
private theorem box27014_7_gram8_checked : box27014_7_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram8_run (by decide +kernel)

private def box27014_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram7_right.bind (run row27014Orientation.signs 17 0x40323241423142602140321042966094925390434231216061404296936461436340))).map Grid.toRows)
private def box27014_7_gram9_run0 : Option (Grid 12) := box27014_7_gram9_run0Rows.map Grid.ofRows
private theorem box27014_7_gram9_run0_eq : (box27014_7_gram7_right.bind (run row27014Orientation.signs 17 0x40323241423142602140321042966094925390434231216061404296936461436340)) = box27014_7_gram9_run0 := by decide +kernel

private theorem box27014_7_gram9_run : box27014_7_gram7_right.bind (run row27014Orientation.signs 17 0x40323241423142602140321042966094925390434231216061404296936461436340) = box27014_7_gram9_run0 :=
  box27014_7_gram9_run0_eq

def box27014_7_gram9 : Tree 12 := .close 17 0x40323241423142602140321042966094925390434231216061404296936461436340
private theorem box27014_7_gram9_checked : box27014_7_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram9_run (by decide +kernel)

def box27014_7_gram7 : Tree 12 := .split 3 0x906280616140 4 6 (-183543774278827) box27014_7_gram8 box27014_7_gram9
private theorem box27014_7_gram7_checked : box27014_7_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram7_run box27014_7_gram7_left_eq box27014_7_gram7_right_eq box27014_7_gram8_checked box27014_7_gram9_checked

def box27014_7_gram3 : Tree 12 := .split 1 0x6394 0 6 (70118228610379) box27014_7_gram4 box27014_7_gram7
private theorem box27014_7_gram3_checked : box27014_7_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram3_run box27014_7_gram3_left_eq box27014_7_gram3_right_eq box27014_7_gram4_checked box27014_7_gram7_checked

private def box27014_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram2_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_7_gram10_run0 : Option (Grid 12) := box27014_7_gram10_run0Rows.map Grid.ofRows
private theorem box27014_7_gram10_run0_eq : (box27014_7_gram2_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_7_gram10_run0 := by decide +kernel

private theorem box27014_7_gram10_run : box27014_7_gram2_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_7_gram10_run0 :=
  box27014_7_gram10_run0_eq

private def box27014_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram10_run0 0 0 0 6 (70118228610379) false).map Grid.toRows)
private def box27014_7_gram10_left : Option (Grid 12) := box27014_7_gram10_leftRows.map Grid.ofRows
private theorem box27014_7_gram10_left_eq : splitChild? row27014Orientation.signs box27014_7_gram10_run0 0 0 0 6 (70118228610379) false = box27014_7_gram10_left := by decide +kernel

private def box27014_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram10_run0 0 0 0 6 (70118228610379) true).map Grid.toRows)
private def box27014_7_gram10_right : Option (Grid 12) := box27014_7_gram10_rightRows.map Grid.ofRows
private theorem box27014_7_gram10_right_eq : splitChild? row27014Orientation.signs box27014_7_gram10_run0 0 0 0 6 (70118228610379) true = box27014_7_gram10_right := by decide +kernel

private def box27014_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram10_left.bind (run row27014Orientation.signs 32 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150614065203210429660525042423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140))).map Grid.toRows)
private def box27014_7_gram11_run0 : Option (Grid 12) := box27014_7_gram11_run0Rows.map Grid.ofRows
private theorem box27014_7_gram11_run0_eq : (box27014_7_gram10_left.bind (run row27014Orientation.signs 32 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150614065203210429660525042423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140)) = box27014_7_gram11_run0 := by decide +kernel

private def box27014_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram11_run0.bind (run row27014Orientation.signs 32 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150))).map Grid.toRows)
private def box27014_7_gram11_run32 : Option (Grid 12) := box27014_7_gram11_run32Rows.map Grid.ofRows
private theorem box27014_7_gram11_run32_eq : (box27014_7_gram11_run0.bind (run row27014Orientation.signs 32 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150)) = box27014_7_gram11_run32 := by decide +kernel

private def box27014_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram11_run32.bind (run row27014Orientation.signs 2 0x40323241))).map Grid.toRows)
private def box27014_7_gram11_run64 : Option (Grid 12) := box27014_7_gram11_run64Rows.map Grid.ofRows
private theorem box27014_7_gram11_run64_eq : (box27014_7_gram11_run32.bind (run row27014Orientation.signs 2 0x40323241)) = box27014_7_gram11_run64 := by decide +kernel

private theorem box27014_7_gram11_run : box27014_7_gram10_left.bind (run row27014Orientation.signs 66 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150614065203210429660525042423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140) = box27014_7_gram11_run64 :=
  run_from_eq row27014Orientation.signs 32 34 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150614065203210429660525042423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140 box27014_7_gram11_run0_eq (run_from_eq row27014Orientation.signs 32 2 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150 box27014_7_gram11_run32_eq (box27014_7_gram11_run64_eq))

def box27014_7_gram11 : Tree 12 := .close 66 0x4032324142502150524032405420541032105042504142312160215054205410321060525042504142315460216021506140652032106052504250414231546021602150614065203210429660525042423154602160215061406520321092b7b28742966052504287614231546021506520321092b7b287718250628761426021606140
private theorem box27014_7_gram11_checked : box27014_7_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram11_run (by decide +kernel)

private def box27014_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340))).map Grid.toRows)
private def box27014_7_gram12_run0 : Option (Grid 12) := box27014_7_gram12_run0Rows.map Grid.ofRows
private theorem box27014_7_gram12_run0_eq : (box27014_7_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340)) = box27014_7_gram12_run0 := by decide +kernel

private theorem box27014_7_gram12_run : box27014_7_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340) = box27014_7_gram12_run0 :=
  box27014_7_gram12_run0_eq

private def box27014_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram12_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27014_7_gram12_left : Option (Grid 12) := box27014_7_gram12_leftRows.map Grid.ofRows
private theorem box27014_7_gram12_left_eq : splitChild? row27014Orientation.signs box27014_7_gram12_run0 0 0 4 6 (-137144582048528) false = box27014_7_gram12_left := by decide +kernel

private def box27014_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram12_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27014_7_gram12_right : Option (Grid 12) := box27014_7_gram12_rightRows.map Grid.ofRows
private theorem box27014_7_gram12_right_eq : splitChild? row27014Orientation.signs box27014_7_gram12_run0 0 0 4 6 (-137144582048528) true = box27014_7_gram12_right := by decide +kernel

private def box27014_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram12_left.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_7_gram13_run0 : Option (Grid 12) := box27014_7_gram13_run0Rows.map Grid.ofRows
private theorem box27014_7_gram13_run0_eq : (box27014_7_gram12_left.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_7_gram13_run0 := by decide +kernel

private theorem box27014_7_gram13_run : box27014_7_gram12_left.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_7_gram13_run0 :=
  box27014_7_gram13_run0_eq

def box27014_7_gram13 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_7_gram13_checked : box27014_7_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram13_run (by decide +kernel)

private def box27014_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram12_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_7_gram14_run0 : Option (Grid 12) := box27014_7_gram14_run0Rows.map Grid.ofRows
private theorem box27014_7_gram14_run0_eq : (box27014_7_gram12_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_7_gram14_run0 := by decide +kernel

private theorem box27014_7_gram14_run : box27014_7_gram12_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_7_gram14_run0 :=
  box27014_7_gram14_run0_eq

def box27014_7_gram14 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_7_gram14_checked : box27014_7_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram14_run (by decide +kernel)

def box27014_7_gram12 : Tree 12 := .split 5 0x91439043936490626340 4 6 (-137144582048528) box27014_7_gram13 box27014_7_gram14
private theorem box27014_7_gram12_checked : box27014_7_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram12_run box27014_7_gram12_left_eq box27014_7_gram12_right_eq box27014_7_gram13_checked box27014_7_gram14_checked

def box27014_7_gram10 : Tree 12 := .split 1 0x4296 0 6 (70118228610379) box27014_7_gram11 box27014_7_gram12
private theorem box27014_7_gram10_checked : box27014_7_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram10_run box27014_7_gram10_left_eq box27014_7_gram10_right_eq box27014_7_gram11_checked box27014_7_gram12_checked

def box27014_7_gram2 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27014_7_gram3 box27014_7_gram10
private theorem box27014_7_gram2_checked : box27014_7_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram2_run box27014_7_gram2_left_eq box27014_7_gram2_right_eq box27014_7_gram3_checked box27014_7_gram10_checked

private def box27014_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram1_right.bind (run row27014Orientation.signs 2 0x32808062))).map Grid.toRows)
private def box27014_7_gram15_run0 : Option (Grid 12) := box27014_7_gram15_run0Rows.map Grid.ofRows
private theorem box27014_7_gram15_run0_eq : (box27014_7_gram1_right.bind (run row27014Orientation.signs 2 0x32808062)) = box27014_7_gram15_run0 := by decide +kernel

private theorem box27014_7_gram15_run : box27014_7_gram1_right.bind (run row27014Orientation.signs 2 0x32808062) = box27014_7_gram15_run0 :=
  box27014_7_gram15_run0_eq

private def box27014_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram15_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27014_7_gram15_left : Option (Grid 12) := box27014_7_gram15_leftRows.map Grid.ofRows
private theorem box27014_7_gram15_left_eq : splitChild? row27014Orientation.signs box27014_7_gram15_run0 0 0 4 6 (-160344178163677) false = box27014_7_gram15_left := by decide +kernel

private def box27014_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram15_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27014_7_gram15_right : Option (Grid 12) := box27014_7_gram15_rightRows.map Grid.ofRows
private theorem box27014_7_gram15_right_eq : splitChild? row27014Orientation.signs box27014_7_gram15_run0 0 0 4 6 (-160344178163677) true = box27014_7_gram15_right := by decide +kernel

private def box27014_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram15_left.bind (run row27014Orientation.signs 2 0x42314296))).map Grid.toRows)
private def box27014_7_gram16_run0 : Option (Grid 12) := box27014_7_gram16_run0Rows.map Grid.ofRows
private theorem box27014_7_gram16_run0_eq : (box27014_7_gram15_left.bind (run row27014Orientation.signs 2 0x42314296)) = box27014_7_gram16_run0 := by decide +kernel

private theorem box27014_7_gram16_run : box27014_7_gram15_left.bind (run row27014Orientation.signs 2 0x42314296) = box27014_7_gram16_run0 :=
  box27014_7_gram16_run0_eq

private def box27014_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram16_run0 0 0 0 6 (160192721331511) false).map Grid.toRows)
private def box27014_7_gram16_left : Option (Grid 12) := box27014_7_gram16_leftRows.map Grid.ofRows
private theorem box27014_7_gram16_left_eq : splitChild? row27014Orientation.signs box27014_7_gram16_run0 0 0 0 6 (160192721331511) false = box27014_7_gram16_left := by decide +kernel

private def box27014_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram16_run0 0 0 0 6 (160192721331511) true).map Grid.toRows)
private def box27014_7_gram16_right : Option (Grid 12) := box27014_7_gram16_rightRows.map Grid.ofRows
private theorem box27014_7_gram16_right_eq : splitChild? row27014Orientation.signs box27014_7_gram16_run0 0 0 0 6 (160192721331511) true = box27014_7_gram16_right := by decide +kernel

private def box27014_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram16_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_7_gram17_run0 : Option (Grid 12) := box27014_7_gram17_run0Rows.map Grid.ofRows
private theorem box27014_7_gram17_run0_eq : (box27014_7_gram16_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_7_gram17_run0 := by decide +kernel

private theorem box27014_7_gram17_run : box27014_7_gram16_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_7_gram17_run0 :=
  box27014_7_gram17_run0_eq

private def box27014_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram17_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27014_7_gram17_left : Option (Grid 12) := box27014_7_gram17_leftRows.map Grid.ofRows
private theorem box27014_7_gram17_left_eq : splitChild? row27014Orientation.signs box27014_7_gram17_run0 0 0 4 6 (-183543774278827) false = box27014_7_gram17_left := by decide +kernel

private def box27014_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram17_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27014_7_gram17_right : Option (Grid 12) := box27014_7_gram17_rightRows.map Grid.ofRows
private theorem box27014_7_gram17_right_eq : splitChild? row27014Orientation.signs box27014_7_gram17_run0 0 0 4 6 (-183543774278827) true = box27014_7_gram17_right := by decide +kernel

private def box27014_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram17_left.bind (run row27014Orientation.signs 10 0x8240842042969280428090864265986480438460))).map Grid.toRows)
private def box27014_7_gram18_run0 : Option (Grid 12) := box27014_7_gram18_run0Rows.map Grid.ofRows
private theorem box27014_7_gram18_run0_eq : (box27014_7_gram17_left.bind (run row27014Orientation.signs 10 0x8240842042969280428090864265986480438460)) = box27014_7_gram18_run0 := by decide +kernel

private theorem box27014_7_gram18_run : box27014_7_gram17_left.bind (run row27014Orientation.signs 10 0x8240842042969280428090864265986480438460) = box27014_7_gram18_run0 :=
  box27014_7_gram18_run0_eq

def box27014_7_gram18 : Tree 12 := .close 10 0x8240842042969280428090864265986480438460
private theorem box27014_7_gram18_checked : box27014_7_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram18_run (by decide +kernel)

private def box27014_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram17_right.bind (run row27014Orientation.signs 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340))).map Grid.toRows)
private def box27014_7_gram19_run0 : Option (Grid 12) := box27014_7_gram19_run0Rows.map Grid.ofRows
private theorem box27014_7_gram19_run0_eq : (box27014_7_gram17_right.bind (run row27014Orientation.signs 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340)) = box27014_7_gram19_run0 := by decide +kernel

private theorem box27014_7_gram19_run : box27014_7_gram17_right.bind (run row27014Orientation.signs 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340) = box27014_7_gram19_run0 :=
  box27014_7_gram19_run0_eq

def box27014_7_gram19 : Tree 12 := .close 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340
private theorem box27014_7_gram19_checked : box27014_7_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram19_run (by decide +kernel)

def box27014_7_gram17 : Tree 12 := .split 1 0x9062 4 6 (-183543774278827) box27014_7_gram18 box27014_7_gram19
private theorem box27014_7_gram17_checked : box27014_7_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram17_run box27014_7_gram17_left_eq box27014_7_gram17_right_eq box27014_7_gram18_checked box27014_7_gram19_checked

private def box27014_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram16_right.bind (run row27014Orientation.signs 18 0x964292818261982164804280618021809860614091869084608498648143804184606120))).map Grid.toRows)
private def box27014_7_gram20_run0 : Option (Grid 12) := box27014_7_gram20_run0Rows.map Grid.ofRows
private theorem box27014_7_gram20_run0_eq : (box27014_7_gram16_right.bind (run row27014Orientation.signs 18 0x964292818261982164804280618021809860614091869084608498648143804184606120)) = box27014_7_gram20_run0 := by decide +kernel

private theorem box27014_7_gram20_run : box27014_7_gram16_right.bind (run row27014Orientation.signs 18 0x964292818261982164804280618021809860614091869084608498648143804184606120) = box27014_7_gram20_run0 :=
  box27014_7_gram20_run0_eq

def box27014_7_gram20 : Tree 12 := .close 18 0x964292818261982164804280618021809860614091869084608498648143804184606120
private theorem box27014_7_gram20_checked : box27014_7_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram20_run (by decide +kernel)

def box27014_7_gram16 : Tree 12 := .split 2 0x42314296 0 6 (160192721331511) box27014_7_gram17 box27014_7_gram20
private theorem box27014_7_gram16_checked : box27014_7_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram16_run box27014_7_gram16_left_eq box27014_7_gram16_right_eq box27014_7_gram17_checked box27014_7_gram20_checked

private def box27014_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram15_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_7_gram21_run0 : Option (Grid 12) := box27014_7_gram21_run0Rows.map Grid.ofRows
private theorem box27014_7_gram21_run0_eq : (box27014_7_gram15_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_7_gram21_run0 := by decide +kernel

private theorem box27014_7_gram21_run : box27014_7_gram15_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_7_gram21_run0 :=
  box27014_7_gram21_run0_eq

private def box27014_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram21_run0 0 0 0 6 (160192721331511) false).map Grid.toRows)
private def box27014_7_gram21_left : Option (Grid 12) := box27014_7_gram21_leftRows.map Grid.ofRows
private theorem box27014_7_gram21_left_eq : splitChild? row27014Orientation.signs box27014_7_gram21_run0 0 0 0 6 (160192721331511) false = box27014_7_gram21_left := by decide +kernel

private def box27014_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram21_run0 0 0 0 6 (160192721331511) true).map Grid.toRows)
private def box27014_7_gram21_right : Option (Grid 12) := box27014_7_gram21_rightRows.map Grid.ofRows
private theorem box27014_7_gram21_right_eq : splitChild? row27014Orientation.signs box27014_7_gram21_run0 0 0 0 6 (160192721331511) true = box27014_7_gram21_right := by decide +kernel

private theorem box27014_7_gram22_run : box27014_7_gram21_left.bind (run row27014Orientation.signs 0 0x0) = box27014_7_gram21_left :=
  run_from_zero row27014Orientation.signs 0 box27014_7_gram21_left

private def box27014_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram21_left 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27014_7_gram22_left : Option (Grid 12) := box27014_7_gram22_leftRows.map Grid.ofRows
private theorem box27014_7_gram22_left_eq : splitChild? row27014Orientation.signs box27014_7_gram21_left 0 0 4 6 (-137144582048528) false = box27014_7_gram22_left := by decide +kernel

private def box27014_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram21_left 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27014_7_gram22_right : Option (Grid 12) := box27014_7_gram22_rightRows.map Grid.ofRows
private theorem box27014_7_gram22_right_eq : splitChild? row27014Orientation.signs box27014_7_gram21_left 0 0 4 6 (-137144582048528) true = box27014_7_gram22_right := by decide +kernel

private def box27014_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram22_left.bind (run row27014Orientation.signs 11 0x40323241423142603240213042963296925393646340))).map Grid.toRows)
private def box27014_7_gram23_run0 : Option (Grid 12) := box27014_7_gram23_run0Rows.map Grid.ofRows
private theorem box27014_7_gram23_run0_eq : (box27014_7_gram22_left.bind (run row27014Orientation.signs 11 0x40323241423142603240213042963296925393646340)) = box27014_7_gram23_run0 := by decide +kernel

private theorem box27014_7_gram23_run : box27014_7_gram22_left.bind (run row27014Orientation.signs 11 0x40323241423142603240213042963296925393646340) = box27014_7_gram23_run0 :=
  box27014_7_gram23_run0_eq

def box27014_7_gram23 : Tree 12 := .close 11 0x40323241423142603240213042963296925393646340
private theorem box27014_7_gram23_checked : box27014_7_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram23_run (by decide +kernel)

private def box27014_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram22_right.bind (run row27014Orientation.signs 13 0x4321426032402130429632969253426121606140936461436340))).map Grid.toRows)
private def box27014_7_gram24_run0 : Option (Grid 12) := box27014_7_gram24_run0Rows.map Grid.ofRows
private theorem box27014_7_gram24_run0_eq : (box27014_7_gram22_right.bind (run row27014Orientation.signs 13 0x4321426032402130429632969253426121606140936461436340)) = box27014_7_gram24_run0 := by decide +kernel

private theorem box27014_7_gram24_run : box27014_7_gram22_right.bind (run row27014Orientation.signs 13 0x4321426032402130429632969253426121606140936461436340) = box27014_7_gram24_run0 :=
  box27014_7_gram24_run0_eq

def box27014_7_gram24 : Tree 12 := .close 13 0x4321426032402130429632969253426121606140936461436340
private theorem box27014_7_gram24_checked : box27014_7_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram24_run (by decide +kernel)

def box27014_7_gram22 : Tree 12 := .split 0 0x0 4 6 (-137144582048528) box27014_7_gram23 box27014_7_gram24
private theorem box27014_7_gram22_checked : box27014_7_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram22_run box27014_7_gram22_left_eq box27014_7_gram22_right_eq box27014_7_gram23_checked box27014_7_gram24_checked

private def box27014_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram21_right.bind (run row27014Orientation.signs 9 0x108680424231218080624261846061406120))).map Grid.toRows)
private def box27014_7_gram25_run0 : Option (Grid 12) := box27014_7_gram25_run0Rows.map Grid.ofRows
private theorem box27014_7_gram25_run0_eq : (box27014_7_gram21_right.bind (run row27014Orientation.signs 9 0x108680424231218080624261846061406120)) = box27014_7_gram25_run0 := by decide +kernel

private theorem box27014_7_gram25_run : box27014_7_gram21_right.bind (run row27014Orientation.signs 9 0x108680424231218080624261846061406120) = box27014_7_gram25_run0 :=
  box27014_7_gram25_run0_eq

def box27014_7_gram25 : Tree 12 := .close 9 0x108680424231218080624261846061406120
private theorem box27014_7_gram25_checked : box27014_7_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram25_run (by decide +kernel)

def box27014_7_gram21 : Tree 12 := .split 1 0x4296 0 6 (160192721331511) box27014_7_gram22 box27014_7_gram25
private theorem box27014_7_gram21_checked : box27014_7_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram21_run box27014_7_gram21_left_eq box27014_7_gram21_right_eq box27014_7_gram22_checked box27014_7_gram25_checked

def box27014_7_gram15 : Tree 12 := .split 2 0x32808062 4 6 (-160344178163677) box27014_7_gram16 box27014_7_gram21
private theorem box27014_7_gram15_checked : box27014_7_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram15_run box27014_7_gram15_left_eq box27014_7_gram15_right_eq box27014_7_gram16_checked box27014_7_gram21_checked

def box27014_7_gram1 : Tree 12 := .split 0 0x0 0 6 (115155474970945) box27014_7_gram2 box27014_7_gram15
private theorem box27014_7_gram1_checked : box27014_7_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram1_run box27014_7_gram1_left_eq box27014_7_gram1_right_eq box27014_7_gram2_checked box27014_7_gram15_checked

private theorem box27014_7_gram26_run : box27014_7_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_7_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_7_gram0_right

private def box27014_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram0_right 0 0 0 6 (110801300219301) false).map Grid.toRows)
private def box27014_7_gram26_left : Option (Grid 12) := box27014_7_gram26_leftRows.map Grid.ofRows
private theorem box27014_7_gram26_left_eq : splitChild? row27014Orientation.signs box27014_7_gram0_right 0 0 0 6 (110801300219301) false = box27014_7_gram26_left := by decide +kernel

private def box27014_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram0_right 0 0 0 6 (110801300219301) true).map Grid.toRows)
private def box27014_7_gram26_right : Option (Grid 12) := box27014_7_gram26_rightRows.map Grid.ofRows
private theorem box27014_7_gram26_right_eq : splitChild? row27014Orientation.signs box27014_7_gram0_right 0 0 0 6 (110801300219301) true = box27014_7_gram26_right := by decide +kernel

private theorem box27014_7_gram27_run : box27014_7_gram26_left.bind (run row27014Orientation.signs 0 0x0) = box27014_7_gram26_left :=
  run_from_zero row27014Orientation.signs 0 box27014_7_gram26_left

private def box27014_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram26_left 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27014_7_gram27_left : Option (Grid 12) := box27014_7_gram27_leftRows.map Grid.ofRows
private theorem box27014_7_gram27_left_eq : splitChild? row27014Orientation.signs box27014_7_gram26_left 0 0 4 6 (-67545793703079) false = box27014_7_gram27_left := by decide +kernel

private def box27014_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram26_left 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27014_7_gram27_right : Option (Grid 12) := box27014_7_gram27_rightRows.map Grid.ofRows
private theorem box27014_7_gram27_right_eq : splitChild? row27014Orientation.signs box27014_7_gram26_left 0 0 4 6 (-67545793703079) true = box27014_7_gram27_right := by decide +kernel

private def box27014_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram27_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_7_gram28_run0 : Option (Grid 12) := box27014_7_gram28_run0Rows.map Grid.ofRows
private theorem box27014_7_gram28_run0_eq : (box27014_7_gram27_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_7_gram28_run0 := by decide +kernel

private theorem box27014_7_gram28_run : box27014_7_gram27_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_7_gram28_run0 :=
  box27014_7_gram28_run0_eq

private def box27014_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram28_run0 0 0 0 6 (67941141234557) false).map Grid.toRows)
private def box27014_7_gram28_left : Option (Grid 12) := box27014_7_gram28_leftRows.map Grid.ofRows
private theorem box27014_7_gram28_left_eq : splitChild? row27014Orientation.signs box27014_7_gram28_run0 0 0 0 6 (67941141234557) false = box27014_7_gram28_left := by decide +kernel

private def box27014_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram28_run0 0 0 0 6 (67941141234557) true).map Grid.toRows)
private def box27014_7_gram28_right : Option (Grid 12) := box27014_7_gram28_rightRows.map Grid.ofRows
private theorem box27014_7_gram28_right_eq : splitChild? row27014Orientation.signs box27014_7_gram28_run0 0 0 0 6 (67941141234557) true = box27014_7_gram28_right := by decide +kernel

private def box27014_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram28_left.bind (run row27014Orientation.signs 9 0x103232412140213032104231426021606140))).map Grid.toRows)
private def box27014_7_gram29_run0 : Option (Grid 12) := box27014_7_gram29_run0Rows.map Grid.ofRows
private theorem box27014_7_gram29_run0_eq : (box27014_7_gram28_left.bind (run row27014Orientation.signs 9 0x103232412140213032104231426021606140)) = box27014_7_gram29_run0 := by decide +kernel

private theorem box27014_7_gram29_run : box27014_7_gram28_left.bind (run row27014Orientation.signs 9 0x103232412140213032104231426021606140) = box27014_7_gram29_run0 :=
  box27014_7_gram29_run0_eq

def box27014_7_gram29 : Tree 12 := .close 9 0x103232412140213032104231426021606140
private theorem box27014_7_gram29_checked : box27014_7_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram29_run (by decide +kernel)

private def box27014_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram28_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_7_gram30_run0 : Option (Grid 12) := box27014_7_gram30_run0Rows.map Grid.ofRows
private theorem box27014_7_gram30_run0_eq : (box27014_7_gram28_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_7_gram30_run0 := by decide +kernel

private theorem box27014_7_gram30_run : box27014_7_gram28_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_7_gram30_run0 :=
  box27014_7_gram30_run0_eq

private def box27014_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram30_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box27014_7_gram30_left : Option (Grid 12) := box27014_7_gram30_leftRows.map Grid.ofRows
private theorem box27014_7_gram30_left_eq : splitChild? row27014Orientation.signs box27014_7_gram30_run0 0 0 4 6 (-90745389818229) false = box27014_7_gram30_left := by decide +kernel

private def box27014_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram30_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box27014_7_gram30_right : Option (Grid 12) := box27014_7_gram30_rightRows.map Grid.ofRows
private theorem box27014_7_gram30_right_eq : splitChild? row27014Orientation.signs box27014_7_gram30_run0 0 0 4 6 (-90745389818229) true = box27014_7_gram30_right := by decide +kernel

private def box27014_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram30_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140))).map Grid.toRows)
private def box27014_7_gram31_run0 : Option (Grid 12) := box27014_7_gram31_run0Rows.map Grid.ofRows
private theorem box27014_7_gram31_run0_eq : (box27014_7_gram30_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140)) = box27014_7_gram31_run0 := by decide +kernel

private theorem box27014_7_gram31_run : box27014_7_gram30_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140) = box27014_7_gram31_run0 :=
  box27014_7_gram31_run0_eq

def box27014_7_gram31 : Tree 12 := .close 7 0x9031913093649164906463406140
private theorem box27014_7_gram31_checked : box27014_7_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram31_run (by decide +kernel)

private def box27014_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram30_right.bind (run row27014Orientation.signs 7 0x6042423142303210429621606140))).map Grid.toRows)
private def box27014_7_gram32_run0 : Option (Grid 12) := box27014_7_gram32_run0Rows.map Grid.ofRows
private theorem box27014_7_gram32_run0_eq : (box27014_7_gram30_right.bind (run row27014Orientation.signs 7 0x6042423142303210429621606140)) = box27014_7_gram32_run0 := by decide +kernel

private theorem box27014_7_gram32_run : box27014_7_gram30_right.bind (run row27014Orientation.signs 7 0x6042423142303210429621606140) = box27014_7_gram32_run0 :=
  box27014_7_gram32_run0_eq

def box27014_7_gram32 : Tree 12 := .close 7 0x6042423142303210429621606140
private theorem box27014_7_gram32_checked : box27014_7_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram32_run (by decide +kernel)

def box27014_7_gram30 : Tree 12 := .split 1 0x9062 4 6 (-90745389818229) box27014_7_gram31 box27014_7_gram32
private theorem box27014_7_gram30_checked : box27014_7_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram30_run box27014_7_gram30_left_eq box27014_7_gram30_right_eq box27014_7_gram31_checked box27014_7_gram32_checked

def box27014_7_gram28 : Tree 12 := .split 3 0x429661436340 0 6 (67941141234557) box27014_7_gram29 box27014_7_gram30
private theorem box27014_7_gram28_checked : box27014_7_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram28_run box27014_7_gram28_left_eq box27014_7_gram28_right_eq box27014_7_gram29_checked box27014_7_gram30_checked

private def box27014_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram27_right.bind (run row27014Orientation.signs 32 0xa8b99143506260529861934154606540614065209143506260526540506260529341546065406520936491435062605254606540634065205062605254606540652050626052546065405062546065406520936461436052546065406340))).map Grid.toRows)
private def box27014_7_gram33_run0 : Option (Grid 12) := box27014_7_gram33_run0Rows.map Grid.ofRows
private theorem box27014_7_gram33_run0_eq : (box27014_7_gram27_right.bind (run row27014Orientation.signs 32 0xa8b99143506260529861934154606540614065209143506260526540506260529341546065406520936491435062605254606540634065205062605254606540652050626052546065405062546065406520936461436052546065406340)) = box27014_7_gram33_run0 := by decide +kernel

private def box27014_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram33_run0.bind (run row27014Orientation.signs 15 0xa8b991435062605298619341546065406140652091435062605265405062))).map Grid.toRows)
private def box27014_7_gram33_run32 : Option (Grid 12) := box27014_7_gram33_run32Rows.map Grid.ofRows
private theorem box27014_7_gram33_run32_eq : (box27014_7_gram33_run0.bind (run row27014Orientation.signs 15 0xa8b991435062605298619341546065406140652091435062605265405062)) = box27014_7_gram33_run32 := by decide +kernel

private theorem box27014_7_gram33_run : box27014_7_gram27_right.bind (run row27014Orientation.signs 47 0xa8b99143506260529861934154606540614065209143506260526540506260529341546065406520936491435062605254606540634065205062605254606540652050626052546065405062546065406520936461436052546065406340) = box27014_7_gram33_run32 :=
  run_from_eq row27014Orientation.signs 32 15 0xa8b99143506260529861934154606540614065209143506260526540506260529341546065406520936491435062605254606540634065205062605254606540652050626052546065405062546065406520936461436052546065406340 box27014_7_gram33_run0_eq (box27014_7_gram33_run32_eq)

private def box27014_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram33_run32 0 0 0 6 (76047513447128) false).map Grid.toRows)
private def box27014_7_gram33_left : Option (Grid 12) := box27014_7_gram33_leftRows.map Grid.ofRows
private theorem box27014_7_gram33_left_eq : splitChild? row27014Orientation.signs box27014_7_gram33_run32 0 0 0 6 (76047513447128) false = box27014_7_gram33_left := by decide +kernel

private def box27014_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram33_run32 0 0 0 6 (76047513447128) true).map Grid.toRows)
private def box27014_7_gram33_right : Option (Grid 12) := box27014_7_gram33_rightRows.map Grid.ofRows
private theorem box27014_7_gram33_right_eq : splitChild? row27014Orientation.signs box27014_7_gram33_run32 0 0 0 6 (76047513447128) true = box27014_7_gram33_right := by decide +kernel

private def box27014_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram33_left.bind (run row27014Orientation.signs 16 0x65836352853253415460635065406520321085a6605250415460216065406520))).map Grid.toRows)
private def box27014_7_gram34_run0 : Option (Grid 12) := box27014_7_gram34_run0Rows.map Grid.ofRows
private theorem box27014_7_gram34_run0_eq : (box27014_7_gram33_left.bind (run row27014Orientation.signs 16 0x65836352853253415460635065406520321085a6605250415460216065406520)) = box27014_7_gram34_run0 := by decide +kernel

private theorem box27014_7_gram34_run : box27014_7_gram33_left.bind (run row27014Orientation.signs 16 0x65836352853253415460635065406520321085a6605250415460216065406520) = box27014_7_gram34_run0 :=
  box27014_7_gram34_run0_eq

def box27014_7_gram34 : Tree 12 := .close 16 0x65836352853253415460635065406520321085a6605250415460216065406520
private theorem box27014_7_gram34_checked : box27014_7_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram34_run (by decide +kernel)

private def box27014_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram33_right.bind (run row27014Orientation.signs 32 0x3194935095409586906285329281504190315460654021306520321085a690539143956293419041504154606540914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520))).map Grid.toRows)
private def box27014_7_gram35_run0 : Option (Grid 12) := box27014_7_gram35_run0Rows.map Grid.ofRows
private theorem box27014_7_gram35_run0_eq : (box27014_7_gram33_right.bind (run row27014Orientation.signs 32 0x3194935095409586906285329281504190315460654021306520321085a690539143956293419041504154606540914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520)) = box27014_7_gram35_run0 := by decide +kernel

private def box27014_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram35_run0.bind (run row27014Orientation.signs 13 0x3194935095409586906285329281504190315460654021306520))).map Grid.toRows)
private def box27014_7_gram35_run32 : Option (Grid 12) := box27014_7_gram35_run32Rows.map Grid.ofRows
private theorem box27014_7_gram35_run32_eq : (box27014_7_gram35_run0.bind (run row27014Orientation.signs 13 0x3194935095409586906285329281504190315460654021306520)) = box27014_7_gram35_run32 := by decide +kernel

private theorem box27014_7_gram35_run : box27014_7_gram33_right.bind (run row27014Orientation.signs 45 0x3194935095409586906285329281504190315460654021306520321085a690539143956293419041504154606540914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520) = box27014_7_gram35_run32 :=
  run_from_eq row27014Orientation.signs 32 13 0x3194935095409586906285329281504190315460654021306520321085a690539143956293419041504154606540914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520 box27014_7_gram35_run0_eq (box27014_7_gram35_run32_eq)

def box27014_7_gram35 : Tree 12 := .close 45 0x3194935095409586906285329281504190315460654021306520321085a690539143956293419041504154606540914365329341504154606540213065203210a8b9936491439861934150415460216021506540634061406520
private theorem box27014_7_gram35_checked : box27014_7_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram35_run (by decide +kernel)

def box27014_7_gram33 : Tree 12 := .split 47 0xa8b99143506260529861934154606540614065209143506260526540506260529341546065406520936491435062605254606540634065205062605254606540652050626052546065405062546065406520936461436052546065406340 0 6 (76047513447128) box27014_7_gram34 box27014_7_gram35
private theorem box27014_7_gram33_checked : box27014_7_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram33_run box27014_7_gram33_left_eq box27014_7_gram33_right_eq box27014_7_gram34_checked box27014_7_gram35_checked

def box27014_7_gram27 : Tree 12 := .split 0 0x0 4 6 (-67545793703079) box27014_7_gram28 box27014_7_gram33
private theorem box27014_7_gram27_checked : box27014_7_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram27_run box27014_7_gram27_left_eq box27014_7_gram27_right_eq box27014_7_gram28_checked box27014_7_gram33_checked

private theorem box27014_7_gram36_run : box27014_7_gram26_right.bind (run row27014Orientation.signs 0 0x0) = box27014_7_gram26_right :=
  run_from_zero row27014Orientation.signs 0 box27014_7_gram26_right

private def box27014_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram26_right 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27014_7_gram36_left : Option (Grid 12) := box27014_7_gram36_leftRows.map Grid.ofRows
private theorem box27014_7_gram36_left_eq : splitChild? row27014Orientation.signs box27014_7_gram26_right 0 0 4 6 (-67545793703079) false = box27014_7_gram36_left := by decide +kernel

private def box27014_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram26_right 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27014_7_gram36_right : Option (Grid 12) := box27014_7_gram36_rightRows.map Grid.ofRows
private theorem box27014_7_gram36_right_eq : splitChild? row27014Orientation.signs box27014_7_gram26_right 0 0 4 6 (-67545793703079) true = box27014_7_gram36_right := by decide +kernel

private def box27014_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram36_left.bind (run row27014Orientation.signs 4 0x6143634042966043))).map Grid.toRows)
private def box27014_7_gram37_run0 : Option (Grid 12) := box27014_7_gram37_run0Rows.map Grid.ofRows
private theorem box27014_7_gram37_run0_eq : (box27014_7_gram36_left.bind (run row27014Orientation.signs 4 0x6143634042966043)) = box27014_7_gram37_run0 := by decide +kernel

private theorem box27014_7_gram37_run : box27014_7_gram36_left.bind (run row27014Orientation.signs 4 0x6143634042966043) = box27014_7_gram37_run0 :=
  box27014_7_gram37_run0_eq

private def box27014_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram37_run0 0 0 0 6 (151700904865169) false).map Grid.toRows)
private def box27014_7_gram37_left : Option (Grid 12) := box27014_7_gram37_leftRows.map Grid.ofRows
private theorem box27014_7_gram37_left_eq : splitChild? row27014Orientation.signs box27014_7_gram37_run0 0 0 0 6 (151700904865169) false = box27014_7_gram37_left := by decide +kernel

private def box27014_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram37_run0 0 0 0 6 (151700904865169) true).map Grid.toRows)
private def box27014_7_gram37_right : Option (Grid 12) := box27014_7_gram37_rightRows.map Grid.ofRows
private theorem box27014_7_gram37_right_eq : splitChild? row27014Orientation.signs box27014_7_gram37_run0 0 0 0 6 (151700904865169) true = box27014_7_gram37_right := by decide +kernel

private def box27014_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram37_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_7_gram38_run0 : Option (Grid 12) := box27014_7_gram38_run0Rows.map Grid.ofRows
private theorem box27014_7_gram38_run0_eq : (box27014_7_gram37_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_7_gram38_run0 := by decide +kernel

private theorem box27014_7_gram38_run : box27014_7_gram37_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_7_gram38_run0 :=
  box27014_7_gram38_run0_eq

private def box27014_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram38_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box27014_7_gram38_left : Option (Grid 12) := box27014_7_gram38_leftRows.map Grid.ofRows
private theorem box27014_7_gram38_left_eq : splitChild? row27014Orientation.signs box27014_7_gram38_run0 0 0 4 6 (-90745389818229) false = box27014_7_gram38_left := by decide +kernel

private def box27014_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram38_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box27014_7_gram38_right : Option (Grid 12) := box27014_7_gram38_rightRows.map Grid.ofRows
private theorem box27014_7_gram38_right_eq : splitChild? row27014Orientation.signs box27014_7_gram38_run0 0 0 4 6 (-90745389818229) true = box27014_7_gram38_right := by decide +kernel

private def box27014_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram38_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140))).map Grid.toRows)
private def box27014_7_gram39_run0 : Option (Grid 12) := box27014_7_gram39_run0Rows.map Grid.ofRows
private theorem box27014_7_gram39_run0_eq : (box27014_7_gram38_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140)) = box27014_7_gram39_run0 := by decide +kernel

private theorem box27014_7_gram39_run : box27014_7_gram38_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140) = box27014_7_gram39_run0 :=
  box27014_7_gram39_run0_eq

def box27014_7_gram39 : Tree 12 := .close 7 0x3190934091409364916490646140
private theorem box27014_7_gram39_checked : box27014_7_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram39_run (by decide +kernel)

private def box27014_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram38_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140))).map Grid.toRows)
private def box27014_7_gram40_run0 : Option (Grid 12) := box27014_7_gram40_run0Rows.map Grid.ofRows
private theorem box27014_7_gram40_run0_eq : (box27014_7_gram38_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140)) = box27014_7_gram40_run0 := by decide +kernel

private theorem box27014_7_gram40_run : box27014_7_gram38_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140) = box27014_7_gram40_run0 :=
  box27014_7_gram40_run0_eq

def box27014_7_gram40 : Tree 12 := .close 6 0x913093109364916490646140
private theorem box27014_7_gram40_checked : box27014_7_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram40_run (by decide +kernel)

def box27014_7_gram38 : Tree 12 := .split 1 0x9062 4 6 (-90745389818229) box27014_7_gram39 box27014_7_gram40
private theorem box27014_7_gram38_checked : box27014_7_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram38_run box27014_7_gram38_left_eq box27014_7_gram38_right_eq box27014_7_gram39_checked box27014_7_gram40_checked

private def box27014_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram37_right.bind (run row27014Orientation.signs 9 0x108680426042423132802180421080622160))).map Grid.toRows)
private def box27014_7_gram41_run0 : Option (Grid 12) := box27014_7_gram41_run0Rows.map Grid.ofRows
private theorem box27014_7_gram41_run0_eq : (box27014_7_gram37_right.bind (run row27014Orientation.signs 9 0x108680426042423132802180421080622160)) = box27014_7_gram41_run0 := by decide +kernel

private theorem box27014_7_gram41_run : box27014_7_gram37_right.bind (run row27014Orientation.signs 9 0x108680426042423132802180421080622160) = box27014_7_gram41_run0 :=
  box27014_7_gram41_run0_eq

def box27014_7_gram41 : Tree 12 := .close 9 0x108680426042423132802180421080622160
private theorem box27014_7_gram41_checked : box27014_7_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram41_run (by decide +kernel)

def box27014_7_gram37 : Tree 12 := .split 4 0x6143634042966043 0 6 (151700904865169) box27014_7_gram38 box27014_7_gram41
private theorem box27014_7_gram37_checked : box27014_7_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27014_7_gram37_run box27014_7_gram37_left_eq box27014_7_gram37_right_eq box27014_7_gram38_checked box27014_7_gram41_checked

private def box27014_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram36_right.bind (run row27014Orientation.signs 30 0x914393419143934191439341914393419143934191439341914393419143934191439341914392769364768163406140a49642969064614360436340))).map Grid.toRows)
private def box27014_7_gram42_run0 : Option (Grid 12) := box27014_7_gram42_run0Rows.map Grid.ofRows
private theorem box27014_7_gram42_run0_eq : (box27014_7_gram36_right.bind (run row27014Orientation.signs 30 0x914393419143934191439341914393419143934191439341914393419143934191439341914392769364768163406140a49642969064614360436340)) = box27014_7_gram42_run0 := by decide +kernel

private theorem box27014_7_gram42_run : box27014_7_gram36_right.bind (run row27014Orientation.signs 30 0x914393419143934191439341914393419143934191439341914393419143934191439341914392769364768163406140a49642969064614360436340) = box27014_7_gram42_run0 :=
  box27014_7_gram42_run0_eq

private def box27014_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram42_run0 0 0 0 6 (138605780703974) false).map Grid.toRows)
private def box27014_7_gram42_left : Option (Grid 12) := box27014_7_gram42_leftRows.map Grid.ofRows
private theorem box27014_7_gram42_left_eq : splitChild? row27014Orientation.signs box27014_7_gram42_run0 0 0 0 6 (138605780703974) false = box27014_7_gram42_left := by decide +kernel

private def box27014_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_7_gram42_run0 0 0 0 6 (138605780703974) true).map Grid.toRows)
private def box27014_7_gram42_right : Option (Grid 12) := box27014_7_gram42_rightRows.map Grid.ofRows
private theorem box27014_7_gram42_right_eq : splitChild? row27014Orientation.signs box27014_7_gram42_run0 0 0 0 6 (138605780703974) true = box27014_7_gram42_right := by decide +kernel

private def box27014_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram42_left.bind (run row27014Orientation.signs 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140))).map Grid.toRows)
private def box27014_7_gram43_run0 : Option (Grid 12) := box27014_7_gram43_run0Rows.map Grid.ofRows
private theorem box27014_7_gram43_run0_eq : (box27014_7_gram42_left.bind (run row27014Orientation.signs 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140)) = box27014_7_gram43_run0 := by decide +kernel

private theorem box27014_7_gram43_run : box27014_7_gram42_left.bind (run row27014Orientation.signs 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140) = box27014_7_gram43_run0 :=
  box27014_7_gram43_run0_eq

def box27014_7_gram43 : Tree 12 := .close 25 0x9341934093109143906293419031914093109276906276429341903142609140423032107496927690627681903121606140
private theorem box27014_7_gram43_checked : box27014_7_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27014_7_gram43_run (by decide +kernel)

private def box27014_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_7_gram42_right.bind (run row27014Orientation.signs 25 0x93419340914090a4a064a4519031a49054639143936290626532a061a1603210218692766143a0627681a061216063406140))).map Grid.toRows)
private def box27014_7_gram44_run0 : Option (Grid 12) := box27014_7_gram44_run0Rows.map Grid.ofRows
private theorem box27014_7_gram44_run0_eq : (box27014_7_gram42_right.bind (run row27014Orientation.signs 25 0x93419340914090a4a064a4519031a49054639143936290626532a061a1603210218692766143a0627681a061216063406140)) = box27014_7_gram44_run0 := by decide +kernel

private theorem box27014_7_gram44_run : box27014_7_gram42_right.bind (run row27014Orientation.signs 25 0x93419340914090a4a064a4519031a49054639143936290626532a061a1603210218692766143a0627681a061216063406140) = box27014_7_gram44_run0 :=
  box27014_7_gram44_run0_eq

def box27014_7_gram44 : Tree 12 := .close 25 0x93419340914090a4a064a4519031a49054639143936290626532a061a1603210218692766143a0627681a061216063406140
private theorem box27014_7_gram44_checked : box27014_7_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27014_7_gram44_run (by decide +kernel)

def box27014_7_gram42 : Tree 12 := .split 30 0x914393419143934191439341914393419143934191439341914393419143934191439341914392769364768163406140a49642969064614360436340 0 6 (138605780703974) box27014_7_gram43 box27014_7_gram44
private theorem box27014_7_gram42_checked : box27014_7_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram42_run box27014_7_gram42_left_eq box27014_7_gram42_right_eq box27014_7_gram43_checked box27014_7_gram44_checked

def box27014_7_gram36 : Tree 12 := .split 0 0x0 4 6 (-67545793703079) box27014_7_gram37 box27014_7_gram42
private theorem box27014_7_gram36_checked : box27014_7_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram36_run box27014_7_gram36_left_eq box27014_7_gram36_right_eq box27014_7_gram37_checked box27014_7_gram42_checked

def box27014_7_gram26 : Tree 12 := .split 0 0x0 0 6 (110801300219301) box27014_7_gram27 box27014_7_gram36
private theorem box27014_7_gram26_checked : box27014_7_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_7_gram26_run box27014_7_gram26_left_eq box27014_7_gram26_right_eq box27014_7_gram27_checked box27014_7_gram36_checked

def box27014_7_gram0 : Tree 12 := .split 9 0x215092b7b287615260528531502132802150 4 6 (-113944985933378) box27014_7_gram1 box27014_7_gram26
private theorem box27014_7_gram0_checked : box27014_7_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_7_start = true :=
  Tree.checkToFrom_split_eq box27014_7_gram0_run box27014_7_gram0_left_eq box27014_7_gram0_right_eq box27014_7_gram1_checked box27014_7_gram26_checked

def box27014_7 : CoherenceTree 12 := .box box27014_7_gram0

theorem box27014_7_checked : box27014_7.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27014_7_gram0)
    box27014_7_start_eq box27014_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
