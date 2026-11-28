module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1671_left.bind (run row27686Orientation.signs 4 0x70838173807387a1))).map Grid.toRows)
private def box27686_30_gram1672_run0 : Option (Grid 12) := box27686_30_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1672_run0_eq : (box27686_30_gram1671_left.bind (run row27686Orientation.signs 4 0x70838173807387a1)) = box27686_30_gram1672_run0 := by decide +kernel

private theorem box27686_30_gram1672_run : box27686_30_gram1671_left.bind (run row27686Orientation.signs 4 0x70838173807387a1) = box27686_30_gram1672_run0 :=
  box27686_30_gram1672_run0_eq

private def box27686_30_gram1672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1672_run0 0 0 1 7 (-50699704257432) false).map Grid.toRows)
private def box27686_30_gram1672_left : Option (Grid 12) := box27686_30_gram1672_leftRows.map Grid.ofRows
private theorem box27686_30_gram1672_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1672_run0 0 0 1 7 (-50699704257432) false = box27686_30_gram1672_left := by decide +kernel

private def box27686_30_gram1672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1672_run0 0 0 1 7 (-50699704257432) true).map Grid.toRows)
private def box27686_30_gram1672_right : Option (Grid 12) := box27686_30_gram1672_rightRows.map Grid.ofRows
private theorem box27686_30_gram1672_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1672_run0 0 0 1 7 (-50699704257432) true = box27686_30_gram1672_right := by decide +kernel

private def box27686_30_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1672_left.bind (run row27686Orientation.signs 13 0x8174817387a18490983084a771838173807387a1a47187317031))).map Grid.toRows)
private def box27686_30_gram1673_run0 : Option (Grid 12) := box27686_30_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1673_run0_eq : (box27686_30_gram1672_left.bind (run row27686Orientation.signs 13 0x8174817387a18490983084a771838173807387a1a47187317031)) = box27686_30_gram1673_run0 := by decide +kernel

private theorem box27686_30_gram1673_run : box27686_30_gram1672_left.bind (run row27686Orientation.signs 13 0x8174817387a18490983084a771838173807387a1a47187317031) = box27686_30_gram1673_run0 :=
  box27686_30_gram1673_run0_eq

def box27686_30_gram1673 : Tree 12 := .close 13 0x8174817387a18490983084a771838173807387a1a47187317031
private theorem box27686_30_gram1673_checked : box27686_30_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1672_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1673_run (by decide +kernel)

private def box27686_30_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1672_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_30_gram1674_run0 : Option (Grid 12) := box27686_30_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1674_run0_eq : (box27686_30_gram1672_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_30_gram1674_run0 := by decide +kernel

private theorem box27686_30_gram1674_run : box27686_30_gram1672_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_30_gram1674_run0 :=
  box27686_30_gram1674_run0_eq

private def box27686_30_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1674_run0 0 0 3 7 (103929748701853) false).map Grid.toRows)
private def box27686_30_gram1674_left : Option (Grid 12) := box27686_30_gram1674_leftRows.map Grid.ofRows
private theorem box27686_30_gram1674_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1674_run0 0 0 3 7 (103929748701853) false = box27686_30_gram1674_left := by decide +kernel

private def box27686_30_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1674_run0 0 0 3 7 (103929748701853) true).map Grid.toRows)
private def box27686_30_gram1674_right : Option (Grid 12) := box27686_30_gram1674_rightRows.map Grid.ofRows
private theorem box27686_30_gram1674_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1674_run0 0 0 3 7 (103929748701853) true = box27686_30_gram1674_right := by decide +kernel

private def box27686_30_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1674_left.bind (run row27686Orientation.signs 15 0xb783b183b083637287a1918032709830b3a8927380737653a37170313270))).map Grid.toRows)
private def box27686_30_gram1675_run0 : Option (Grid 12) := box27686_30_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1675_run0_eq : (box27686_30_gram1674_left.bind (run row27686Orientation.signs 15 0xb783b183b083637287a1918032709830b3a8927380737653a37170313270)) = box27686_30_gram1675_run0 := by decide +kernel

private theorem box27686_30_gram1675_run : box27686_30_gram1674_left.bind (run row27686Orientation.signs 15 0xb783b183b083637287a1918032709830b3a8927380737653a37170313270) = box27686_30_gram1675_run0 :=
  box27686_30_gram1675_run0_eq

private def box27686_30_gram1675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1675_run0 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1675_left : Option (Grid 12) := box27686_30_gram1675_leftRows.map Grid.ofRows
private theorem box27686_30_gram1675_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1675_run0 0 0 1 10 (41103732437500) false = box27686_30_gram1675_left := by decide +kernel

private def box27686_30_gram1675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1675_run0 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1675_right : Option (Grid 12) := box27686_30_gram1675_rightRows.map Grid.ofRows
private theorem box27686_30_gram1675_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1675_run0 0 0 1 10 (41103732437500) true = box27686_30_gram1675_right := by decide +kernel

private def box27686_30_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1675_left.bind (run row27686Orientation.signs 29 0x8490637098408173807360734081637161a5607287a184a1a671a451849061a57081a6719831903161a5918381738073765387a175a154a1a471))).map Grid.toRows)
private def box27686_30_gram1676_run0 : Option (Grid 12) := box27686_30_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1676_run0_eq : (box27686_30_gram1675_left.bind (run row27686Orientation.signs 29 0x8490637098408173807360734081637161a5607287a184a1a671a451849061a57081a6719831903161a5918381738073765387a175a154a1a471)) = box27686_30_gram1676_run0 := by decide +kernel

private theorem box27686_30_gram1676_run : box27686_30_gram1675_left.bind (run row27686Orientation.signs 29 0x8490637098408173807360734081637161a5607287a184a1a671a451849061a57081a6719831903161a5918381738073765387a175a154a1a471) = box27686_30_gram1676_run0 :=
  box27686_30_gram1676_run0_eq

private def box27686_30_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1676_run0 0 0 1 7 (-40288038105517) false).map Grid.toRows)
private def box27686_30_gram1676_left : Option (Grid 12) := box27686_30_gram1676_leftRows.map Grid.ofRows
private theorem box27686_30_gram1676_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1676_run0 0 0 1 7 (-40288038105517) false = box27686_30_gram1676_left := by decide +kernel

private def box27686_30_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1676_run0 0 0 1 7 (-40288038105517) true).map Grid.toRows)
private def box27686_30_gram1676_right : Option (Grid 12) := box27686_30_gram1676_rightRows.map Grid.ofRows
private theorem box27686_30_gram1676_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1676_run0 0 0 1 7 (-40288038105517) true = box27686_30_gram1676_right := by decide +kernel

private def box27686_30_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1676_left.bind (run row27686Orientation.signs 7 0x873171848174817387a184718741))).map Grid.toRows)
private def box27686_30_gram1677_run0 : Option (Grid 12) := box27686_30_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1677_run0_eq : (box27686_30_gram1676_left.bind (run row27686Orientation.signs 7 0x873171848174817387a184718741)) = box27686_30_gram1677_run0 := by decide +kernel

private theorem box27686_30_gram1677_run : box27686_30_gram1676_left.bind (run row27686Orientation.signs 7 0x873171848174817387a184718741) = box27686_30_gram1677_run0 :=
  box27686_30_gram1677_run0_eq

def box27686_30_gram1677 : Tree 12 := .close 7 0x873171848174817387a184718741
private theorem box27686_30_gram1677_checked : box27686_30_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1676_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1677_run (by decide +kernel)

private def box27686_30_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1676_right.bind (run row27686Orientation.signs 32 0x84b0b49090b8b098b06298406087b285b25387a1b398b586867385738273527381738073765387a184a182a15371a4518541754184906370327098406375817380737653607287a175a154a17081a47175417031))).map Grid.toRows)
private def box27686_30_gram1678_run0 : Option (Grid 12) := box27686_30_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1678_run0_eq : (box27686_30_gram1676_right.bind (run row27686Orientation.signs 32 0x84b0b49090b8b098b06298406087b285b25387a1b398b586867385738273527381738073765387a184a182a15371a4518541754184906370327098406375817380737653607287a175a154a17081a47175417031)) = box27686_30_gram1678_run0 := by decide +kernel

private def box27686_30_gram1678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1678_run0.bind (run row27686Orientation.signs 10 0x84b0b49090b8b098b06298406087b285b25387a1))).map Grid.toRows)
private def box27686_30_gram1678_run32 : Option (Grid 12) := box27686_30_gram1678_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1678_run32_eq : (box27686_30_gram1678_run0.bind (run row27686Orientation.signs 10 0x84b0b49090b8b098b06298406087b285b25387a1)) = box27686_30_gram1678_run32 := by decide +kernel

private theorem box27686_30_gram1678_run : box27686_30_gram1676_right.bind (run row27686Orientation.signs 42 0x84b0b49090b8b098b06298406087b285b25387a1b398b586867385738273527381738073765387a184a182a15371a4518541754184906370327098406375817380737653607287a175a154a17081a47175417031) = box27686_30_gram1678_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x84b0b49090b8b098b06298406087b285b25387a1b398b586867385738273527381738073765387a184a182a15371a4518541754184906370327098406375817380737653607287a175a154a17081a47175417031 box27686_30_gram1678_run0_eq (box27686_30_gram1678_run32_eq)

def box27686_30_gram1678 : Tree 12 := .close 42 0x84b0b49090b8b098b06298406087b285b25387a1b398b586867385738273527381738073765387a184a182a15371a4518541754184906370327098406375817380737653607287a175a154a17081a47175417031
private theorem box27686_30_gram1678_checked : box27686_30_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1676_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1678_run (by decide +kernel)

def box27686_30_gram1676 : Tree 12 := .split 29 0x8490637098408173807360734081637161a5607287a184a1a671a451849061a57081a6719831903161a5918381738073765387a175a154a1a471 1 7 (-40288038105517) box27686_30_gram1677 box27686_30_gram1678
private theorem box27686_30_gram1676_checked : box27686_30_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1675_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1676_run box27686_30_gram1676_left_eq box27686_30_gram1676_right_eq box27686_30_gram1677_checked box27686_30_gram1678_checked

private def box27686_30_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1675_right.bind (run row27686Orientation.signs 7 0x6372849097837653983191838173))).map Grid.toRows)
private def box27686_30_gram1679_run0 : Option (Grid 12) := box27686_30_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1679_run0_eq : (box27686_30_gram1675_right.bind (run row27686Orientation.signs 7 0x6372849097837653983191838173)) = box27686_30_gram1679_run0 := by decide +kernel

private theorem box27686_30_gram1679_run : box27686_30_gram1675_right.bind (run row27686Orientation.signs 7 0x6372849097837653983191838173) = box27686_30_gram1679_run0 :=
  box27686_30_gram1679_run0_eq

private def box27686_30_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1679_run0 0 0 1 7 (-40288038105517) false).map Grid.toRows)
private def box27686_30_gram1679_left : Option (Grid 12) := box27686_30_gram1679_leftRows.map Grid.ofRows
private theorem box27686_30_gram1679_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1679_run0 0 0 1 7 (-40288038105517) false = box27686_30_gram1679_left := by decide +kernel

private def box27686_30_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1679_run0 0 0 1 7 (-40288038105517) true).map Grid.toRows)
private def box27686_30_gram1679_right : Option (Grid 12) := box27686_30_gram1679_rightRows.map Grid.ofRows
private theorem box27686_30_gram1679_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1679_run0 0 0 1 7 (-40288038105517) true = box27686_30_gram1679_right := by decide +kernel

private def box27686_30_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1679_left.bind (run row27686Orientation.signs 16 0x87a18741849098408193408184719031917491838173807387a184a1a4717031))).map Grid.toRows)
private def box27686_30_gram1680_run0 : Option (Grid 12) := box27686_30_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1680_run0_eq : (box27686_30_gram1679_left.bind (run row27686Orientation.signs 16 0x87a18741849098408193408184719031917491838173807387a184a1a4717031)) = box27686_30_gram1680_run0 := by decide +kernel

private theorem box27686_30_gram1680_run : box27686_30_gram1679_left.bind (run row27686Orientation.signs 16 0x87a18741849098408193408184719031917491838173807387a184a1a4717031) = box27686_30_gram1680_run0 :=
  box27686_30_gram1680_run0_eq

def box27686_30_gram1680 : Tree 12 := .close 16 0x87a18741849098408193408184719031917491838173807387a184a1a4717031
private theorem box27686_30_gram1680_checked : box27686_30_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1679_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1680_run (by decide +kernel)

private def box27686_30_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1679_right.bind (run row27686Orientation.signs 27 0x8490637040816073765384a1a671a27184906370217376538571547153719831903132706375b19381738073607287a175a1a4717031))).map Grid.toRows)
private def box27686_30_gram1681_run0 : Option (Grid 12) := box27686_30_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1681_run0_eq : (box27686_30_gram1679_right.bind (run row27686Orientation.signs 27 0x8490637040816073765384a1a671a27184906370217376538571547153719831903132706375b19381738073607287a175a1a4717031)) = box27686_30_gram1681_run0 := by decide +kernel

private theorem box27686_30_gram1681_run : box27686_30_gram1679_right.bind (run row27686Orientation.signs 27 0x8490637040816073765384a1a671a27184906370217376538571547153719831903132706375b19381738073607287a175a1a4717031) = box27686_30_gram1681_run0 :=
  box27686_30_gram1681_run0_eq

private def box27686_30_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1681_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram1681_left : Option (Grid 12) := box27686_30_gram1681_leftRows.map Grid.ofRows
private theorem box27686_30_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1681_run0 0 0 3 7 (98063949202180) false = box27686_30_gram1681_left := by decide +kernel

private def box27686_30_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1681_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram1681_right : Option (Grid 12) := box27686_30_gram1681_rightRows.map Grid.ofRows
private theorem box27686_30_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1681_run0 0 0 3 7 (98063949202180) true = box27686_30_gram1681_right := by decide +kernel

private def box27686_30_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1681_left.bind (run row27686Orientation.signs 30 0x918398b0b098b0626087b285b253b398b586857382735273763287a185a19831637032708640608764a5918381738073a65376536072a37153717031))).map Grid.toRows)
private def box27686_30_gram1682_run0 : Option (Grid 12) := box27686_30_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1682_run0_eq : (box27686_30_gram1681_left.bind (run row27686Orientation.signs 30 0x918398b0b098b0626087b285b253b398b586857382735273763287a185a19831637032708640608764a5918381738073a65376536072a37153717031)) = box27686_30_gram1682_run0 := by decide +kernel

private theorem box27686_30_gram1682_run : box27686_30_gram1681_left.bind (run row27686Orientation.signs 30 0x918398b0b098b0626087b285b253b398b586857382735273763287a185a19831637032708640608764a5918381738073a65376536072a37153717031) = box27686_30_gram1682_run0 :=
  box27686_30_gram1682_run0_eq

def box27686_30_gram1682 : Tree 12 := .close 30 0x918398b0b098b0626087b285b253b398b586857382735273763287a185a19831637032708640608764a5918381738073a65376536072a37153717031
private theorem box27686_30_gram1682_checked : box27686_30_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1681_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1682_run (by decide +kernel)

private def box27686_30_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1681_right.bind (run row27686Orientation.signs 32 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b78195419831903192a0b18063703270b098b1976087a983918352738173a07380736072b781a37197317031))).map Grid.toRows)
private def box27686_30_gram1683_run0 : Option (Grid 12) := box27686_30_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1683_run0_eq : (box27686_30_gram1681_right.bind (run row27686Orientation.signs 32 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b78195419831903192a0b18063703270b098b1976087a983918352738173a07380736072b781a37197317031)) = box27686_30_gram1683_run0 := by decide +kernel

private def box27686_30_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1683_run0.bind (run row27686Orientation.signs 10 0x918398b0b062b281b180b098b297b19760879783))).map Grid.toRows)
private def box27686_30_gram1683_run32 : Option (Grid 12) := box27686_30_gram1683_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1683_run32_eq : (box27686_30_gram1683_run0.bind (run row27686Orientation.signs 10 0x918398b0b062b281b180b098b297b19760879783)) = box27686_30_gram1683_run32 := by decide +kernel

private theorem box27686_30_gram1683_run : box27686_30_gram1681_right.bind (run row27686Orientation.signs 42 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b78195419831903192a0b18063703270b098b1976087a983918352738173a07380736072b781a37197317031) = box27686_30_gram1683_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b78195419831903192a0b18063703270b098b1976087a983918352738173a07380736072b781a37197317031 box27686_30_gram1683_run0_eq (box27686_30_gram1683_run32_eq)

def box27686_30_gram1683 : Tree 12 := .close 42 0x918398b0b062b281b180b098b297b197608797839183827381732173807376539253b06287a182a1b78195419831903192a0b18063703270b098b1976087a983918352738173a07380736072b781a37197317031
private theorem box27686_30_gram1683_checked : box27686_30_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1681_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1683_run (by decide +kernel)

def box27686_30_gram1681 : Tree 12 := .split 27 0x8490637040816073765384a1a671a27184906370217376538571547153719831903132706375b19381738073607287a175a1a4717031 3 7 (98063949202180) box27686_30_gram1682 box27686_30_gram1683
private theorem box27686_30_gram1681_checked : box27686_30_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1679_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1681_run box27686_30_gram1681_left_eq box27686_30_gram1681_right_eq box27686_30_gram1682_checked box27686_30_gram1683_checked

def box27686_30_gram1679 : Tree 12 := .split 7 0x6372849097837653983191838173 1 7 (-40288038105517) box27686_30_gram1680 box27686_30_gram1681
private theorem box27686_30_gram1679_checked : box27686_30_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1675_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1679_run box27686_30_gram1679_left_eq box27686_30_gram1679_right_eq box27686_30_gram1680_checked box27686_30_gram1681_checked

def box27686_30_gram1675 : Tree 12 := .split 15 0xb783b183b083637287a1918032709830b3a8927380737653a37170313270 1 10 (41103732437500) box27686_30_gram1676 box27686_30_gram1679
private theorem box27686_30_gram1675_checked : box27686_30_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1674_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1675_run box27686_30_gram1675_left_eq box27686_30_gram1675_right_eq box27686_30_gram1676_checked box27686_30_gram1679_checked

private def box27686_30_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1674_right.bind (run row27686Orientation.signs 32 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b1939783b1839183817387a17081b3988173637287a198313270b0a8a983b78391837083a27392738173a07380737653914363729871a37143719731873170313270))).map Grid.toRows)
private def box27686_30_gram1684_run0 : Option (Grid 12) := box27686_30_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1684_run0_eq : (box27686_30_gram1674_right.bind (run row27686Orientation.signs 32 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b1939783b1839183817387a17081b3988173637287a198313270b0a8a983b78391837083a27392738173a07380737653914363729871a37143719731873170313270)) = box27686_30_gram1684_run0 := by decide +kernel

private def box27686_30_gram1684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1684_run0.bind (run row27686Orientation.signs 18 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b193))).map Grid.toRows)
private def box27686_30_gram1684_run32 : Option (Grid 12) := box27686_30_gram1684_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1684_run32_eq : (box27686_30_gram1684_run0.bind (run row27686Orientation.signs 18 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b193)) = box27686_30_gram1684_run32 := by decide +kernel

private theorem box27686_30_gram1684_run : box27686_30_gram1674_right.bind (run row27686Orientation.signs 50 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b1939783b1839183817387a17081b3988173637287a198313270b0a8a983b78391837083a27392738173a07380737653914363729871a37143719731873170313270) = box27686_30_gram1684_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b1939783b1839183817387a17081b3988173637287a198313270b0a8a983b78391837083a27392738173a07380737653914363729871a37143719731873170313270 box27686_30_gram1684_run0_eq (box27686_30_gram1684_run32_eq)

private def box27686_30_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1684_run32 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1684_left : Option (Grid 12) := box27686_30_gram1684_leftRows.map Grid.ofRows
private theorem box27686_30_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1684_run32 0 0 1 10 (41103732437500) false = box27686_30_gram1684_left := by decide +kernel

private def box27686_30_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1684_run32 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1684_right : Option (Grid 12) := box27686_30_gram1684_rightRows.map Grid.ofRows
private theorem box27686_30_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1684_run32 0 0 1 10 (41103732437500) true = box27686_30_gram1684_right := by decide +kernel

private def box27686_30_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1684_left.bind (run row27686Orientation.signs 25 0x831080b990b8b072b2a1ba81b7817081a27198318731803121a0b1a9a98391837183817387a1ba81a381a081ba71a971a271))).map Grid.toRows)
private def box27686_30_gram1685_run0 : Option (Grid 12) := box27686_30_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1685_run0_eq : (box27686_30_gram1684_left.bind (run row27686Orientation.signs 25 0x831080b990b8b072b2a1ba81b7817081a27198318731803121a0b1a9a98391837183817387a1ba81a381a081ba71a971a271)) = box27686_30_gram1685_run0 := by decide +kernel

private theorem box27686_30_gram1685_run : box27686_30_gram1684_left.bind (run row27686Orientation.signs 25 0x831080b990b8b072b2a1ba81b7817081a27198318731803121a0b1a9a98391837183817387a1ba81a381a081ba71a971a271) = box27686_30_gram1685_run0 :=
  box27686_30_gram1685_run0_eq

def box27686_30_gram1685 : Tree 12 := .close 25 0x831080b990b8b072b2a1ba81b7817081a27198318731803121a0b1a9a98391837183817387a1ba81a381a081ba71a971a271
private theorem box27686_30_gram1685_checked : box27686_30_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1684_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1685_run (by decide +kernel)

private def box27686_30_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1684_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b19763759783918371838173807360737653607287a175a184a1b781a08170814081a971a471a27198319031803170318490b1976375978391837183817387a175a1))).map Grid.toRows)
private def box27686_30_gram1686_run0 : Option (Grid 12) := box27686_30_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1686_run0_eq : (box27686_30_gram1684_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b19763759783918371838173807360737653607287a175a184a1b781a08170814081a971a471a27198319031803170318490b1976375978391837183817387a175a1)) = box27686_30_gram1686_run0 := by decide +kernel

private def box27686_30_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1686_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b197))).map Grid.toRows)
private def box27686_30_gram1686_run32 : Option (Grid 12) := box27686_30_gram1686_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1686_run32_eq : (box27686_30_gram1686_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b197)) = box27686_30_gram1686_run32 := by decide +kernel

private def box27686_30_gram1686_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1686_run32.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b19763756175))).map Grid.toRows)
private def box27686_30_gram1686_run64 : Option (Grid 12) := box27686_30_gram1686_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1686_run64_eq : (box27686_30_gram1686_run32.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b19763756175)) = box27686_30_gram1686_run64 := by decide +kernel

private def box27686_30_gram1686_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1686_run64.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b281))).map Grid.toRows)
private def box27686_30_gram1686_run96 : Option (Grid 12) := box27686_30_gram1686_run96Rows.map Grid.ofRows
private theorem box27686_30_gram1686_run96_eq : (box27686_30_gram1686_run64.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b281)) = box27686_30_gram1686_run96 := by decide +kernel

private def box27686_30_gram1686_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1686_run96.bind (run row27686Orientation.signs 30 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653))).map Grid.toRows)
private def box27686_30_gram1686_run128 : Option (Grid 12) := box27686_30_gram1686_run128Rows.map Grid.ofRows
private theorem box27686_30_gram1686_run128_eq : (box27686_30_gram1686_run96.bind (run row27686Orientation.signs 30 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653)) = box27686_30_gram1686_run128 := by decide +kernel

private theorem box27686_30_gram1686_run : box27686_30_gram1684_right.bind (run row27686Orientation.signs 158 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b19763759783918371838173807360737653607287a175a184a1b781a08170814081a971a471a27198319031803170318490b1976375978391837183817387a175a1) = box27686_30_gram1686_run128 :=
  run_from_eq row27686Orientation.signs 32 126 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b19763759783918371838173807360737653607287a175a184a1b781a08170814081a971a471a27198319031803170318490b1976375978391837183817387a175a1 box27686_30_gram1686_run0_eq (run_from_eq row27686Orientation.signs 32 94 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b197 box27686_30_gram1686_run32_eq (run_from_eq row27686Orientation.signs 32 62 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b19763756175 box27686_30_gram1686_run64_eq (run_from_eq row27686Orientation.signs 32 30 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b281 box27686_30_gram1686_run96_eq (box27686_30_gram1686_run128_eq))))

def box27686_30_gram1686 : Tree 12 := .close 158 0x90b8b072b781b281b180b1a2b072b781a271ba802180b1a982b6b072b781ba808640b1a9647360737653b072b2a1b781ba80a9806370b1a960737653b072b2a1a27164518490ba8021806370b09882b6807360737653b07287a154a1b781a481b28163708640b1a9b19782b664738273607376536072ba81b781b2814390a980637032708640b1a9b197647382736073765382a1ba81b781a08170814081ba71a971645198319031703121a084904390a9806370b297b197637561759783b183918371838173807360737653607287a175a184a154a1b781a481a08170814081a4714371a27198319031703192a021a08490a98063703270b398b19763759783918371838173807360737653607287a175a184a1b781a08170814081a971a471a27198319031803170318490b1976375978391837183817387a175a1
private theorem box27686_30_gram1686_checked : box27686_30_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1684_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1686_run (by decide +kernel)

def box27686_30_gram1684 : Tree 12 := .split 50 0xb781b197b781b197b7819783b183b398b19781732173807387a1b781983197313270b1939783b1839183817387a17081b3988173637287a198313270b0a8a983b78391837083a27392738173a07380737653914363729871a37143719731873170313270 1 10 (41103732437500) box27686_30_gram1685 box27686_30_gram1686
private theorem box27686_30_gram1684_checked : box27686_30_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1674_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1684_run box27686_30_gram1684_left_eq box27686_30_gram1684_right_eq box27686_30_gram1685_checked box27686_30_gram1686_checked

def box27686_30_gram1674 : Tree 12 := .split 2 0x75a17031 3 7 (103929748701853) box27686_30_gram1675 box27686_30_gram1684
private theorem box27686_30_gram1674_checked : box27686_30_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1672_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1674_run box27686_30_gram1674_left_eq box27686_30_gram1674_right_eq box27686_30_gram1675_checked box27686_30_gram1684_checked

def box27686_30_gram1672 : Tree 12 := .split 4 0x70838173807387a1 1 7 (-50699704257432) box27686_30_gram1673 box27686_30_gram1674
theorem box27686_30_gram1672_checked : box27686_30_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1671_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1672_run box27686_30_gram1672_left_eq box27686_30_gram1672_right_eq box27686_30_gram1673_checked box27686_30_gram1674_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
