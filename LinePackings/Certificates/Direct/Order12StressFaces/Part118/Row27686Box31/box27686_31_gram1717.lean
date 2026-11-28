module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1705_right.bind (run row27686Orientation.signs 5 0x92733270914343717031))).map Grid.toRows)
private def box27686_31_gram1717_run0 : Option (Grid 12) := box27686_31_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1717_run0_eq : (box27686_31_gram1705_right.bind (run row27686Orientation.signs 5 0x92733270914343717031)) = box27686_31_gram1717_run0 := by decide +kernel

private theorem box27686_31_gram1717_run : box27686_31_gram1705_right.bind (run row27686Orientation.signs 5 0x92733270914343717031) = box27686_31_gram1717_run0 :=
  box27686_31_gram1717_run0_eq

private def box27686_31_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1717_run0 0 0 1 10 (41630651223080) false).map Grid.toRows)
private def box27686_31_gram1717_left : Option (Grid 12) := box27686_31_gram1717_leftRows.map Grid.ofRows
private theorem box27686_31_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1717_run0 0 0 1 10 (41630651223080) false = box27686_31_gram1717_left := by decide +kernel

private def box27686_31_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1717_run0 0 0 1 10 (41630651223080) true).map Grid.toRows)
private def box27686_31_gram1717_right : Option (Grid 12) := box27686_31_gram1717_rightRows.map Grid.ofRows
private theorem box27686_31_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1717_run0 0 0 1 10 (41630651223080) true = box27686_31_gram1717_right := by decide +kernel

private def box27686_31_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1717_left.bind (run row27686Orientation.signs 18 0x9783b083849098404081637284a18490b3a884a781738073765387a175a1a471a371a451))).map Grid.toRows)
private def box27686_31_gram1718_run0 : Option (Grid 12) := box27686_31_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1718_run0_eq : (box27686_31_gram1717_left.bind (run row27686Orientation.signs 18 0x9783b083849098404081637284a18490b3a884a781738073765387a175a1a471a371a451)) = box27686_31_gram1718_run0 := by decide +kernel

private theorem box27686_31_gram1718_run : box27686_31_gram1717_left.bind (run row27686Orientation.signs 18 0x9783b083849098404081637284a18490b3a884a781738073765387a175a1a471a371a451) = box27686_31_gram1718_run0 :=
  box27686_31_gram1718_run0_eq

private def box27686_31_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1718_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1718_left : Option (Grid 12) := box27686_31_gram1718_leftRows.map Grid.ofRows
private theorem box27686_31_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1718_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1718_left := by decide +kernel

private def box27686_31_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1718_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1718_right : Option (Grid 12) := box27686_31_gram1718_rightRows.map Grid.ofRows
private theorem box27686_31_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1718_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1718_right := by decide +kernel

private def box27686_31_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1718_left.bind (run row27686Orientation.signs 20 0x80948493807387a187914391408198718471974190319174817491838173807387a184a1a4717031))).map Grid.toRows)
private def box27686_31_gram1719_run0 : Option (Grid 12) := box27686_31_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1719_run0_eq : (box27686_31_gram1718_left.bind (run row27686Orientation.signs 20 0x80948493807387a187914391408198718471974190319174817491838173807387a184a1a4717031)) = box27686_31_gram1719_run0 := by decide +kernel

private theorem box27686_31_gram1719_run : box27686_31_gram1718_left.bind (run row27686Orientation.signs 20 0x80948493807387a187914391408198718471974190319174817491838173807387a184a1a4717031) = box27686_31_gram1719_run0 :=
  box27686_31_gram1719_run0_eq

def box27686_31_gram1719 : Tree 12 := .close 20 0x80948493807387a187914391408198718471974190319174817491838173807387a184a1a4717031
private theorem box27686_31_gram1719_checked : box27686_31_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1718_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1719_run (by decide +kernel)

private def box27686_31_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1718_right.bind (run row27686Orientation.signs 19 0x8640608764a59574a65376536370608780737653607287a175a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_31_gram1720_run0 : Option (Grid 12) := box27686_31_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1720_run0_eq : (box27686_31_gram1718_right.bind (run row27686Orientation.signs 19 0x8640608764a59574a65376536370608780737653607287a175a1a4715471a371537175417031)) = box27686_31_gram1720_run0 := by decide +kernel

private theorem box27686_31_gram1720_run : box27686_31_gram1718_right.bind (run row27686Orientation.signs 19 0x8640608764a59574a65376536370608780737653607287a175a1a4715471a371537175417031) = box27686_31_gram1720_run0 :=
  box27686_31_gram1720_run0_eq

private def box27686_31_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1720_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram1720_left : Option (Grid 12) := box27686_31_gram1720_leftRows.map Grid.ofRows
private theorem box27686_31_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1720_run0 0 0 3 7 (86676767153146) false = box27686_31_gram1720_left := by decide +kernel

private def box27686_31_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1720_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram1720_right : Option (Grid 12) := box27686_31_gram1720_rightRows.map Grid.ofRows
private theorem box27686_31_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1720_run0 0 0 3 7 (86676767153146) true = box27686_31_gram1720_right := by decide +kernel

private def box27686_31_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1720_left.bind (run row27686Orientation.signs 31 0xb490b48090b8b098b062849098406087b2858593827352738073b25387a184a140813270b3a8b5869574859397838573527381736072a371537170313270))).map Grid.toRows)
private def box27686_31_gram1721_run0 : Option (Grid 12) := box27686_31_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1721_run0_eq : (box27686_31_gram1720_left.bind (run row27686Orientation.signs 31 0xb490b48090b8b098b062849098406087b2858593827352738073b25387a184a140813270b3a8b5869574859397838573527381736072a371537170313270)) = box27686_31_gram1721_run0 := by decide +kernel

private theorem box27686_31_gram1721_run : box27686_31_gram1720_left.bind (run row27686Orientation.signs 31 0xb490b48090b8b098b062849098406087b2858593827352738073b25387a184a140813270b3a8b5869574859397838573527381736072a371537170313270) = box27686_31_gram1721_run0 :=
  box27686_31_gram1721_run0_eq

def box27686_31_gram1721 : Tree 12 := .close 31 0xb490b48090b8b098b062849098406087b2858593827352738073b25387a184a140813270b3a8b5869574859397838573527381736072a371537170313270
private theorem box27686_31_gram1721_checked : box27686_31_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1720_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1721_run (by decide +kernel)

private def box27686_31_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1720_right.bind (run row27686Orientation.signs 29 0xb490b48090b8b098b0624081849098406087b285827380737653b25387a184a13270b3a8b58685939573857352738173a3715371703163703270))).map Grid.toRows)
private def box27686_31_gram1722_run0 : Option (Grid 12) := box27686_31_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1722_run0_eq : (box27686_31_gram1720_right.bind (run row27686Orientation.signs 29 0xb490b48090b8b098b0624081849098406087b285827380737653b25387a184a13270b3a8b58685939573857352738173a3715371703163703270)) = box27686_31_gram1722_run0 := by decide +kernel

private theorem box27686_31_gram1722_run : box27686_31_gram1720_right.bind (run row27686Orientation.signs 29 0xb490b48090b8b098b0624081849098406087b285827380737653b25387a184a13270b3a8b58685939573857352738173a3715371703163703270) = box27686_31_gram1722_run0 :=
  box27686_31_gram1722_run0_eq

def box27686_31_gram1722 : Tree 12 := .close 29 0xb490b48090b8b098b0624081849098406087b285827380737653b25387a184a13270b3a8b58685939573857352738173a3715371703163703270
private theorem box27686_31_gram1722_checked : box27686_31_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1720_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1722_run (by decide +kernel)

def box27686_31_gram1720 : Tree 12 := .split 19 0x8640608764a59574a65376536370608780737653607287a175a1a4715471a371537175417031 3 7 (86676767153146) box27686_31_gram1721 box27686_31_gram1722
private theorem box27686_31_gram1720_checked : box27686_31_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1718_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1720_run box27686_31_gram1720_left_eq box27686_31_gram1720_right_eq box27686_31_gram1721_checked box27686_31_gram1722_checked

def box27686_31_gram1718 : Tree 12 := .split 18 0x9783b083849098404081637284a18490b3a884a781738073765387a175a1a471a371a451 1 7 (-41300402572187) box27686_31_gram1719 box27686_31_gram1720
private theorem box27686_31_gram1718_checked : box27686_31_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1717_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1718_run box27686_31_gram1718_left_eq box27686_31_gram1718_right_eq box27686_31_gram1719_checked box27686_31_gram1720_checked

private def box27686_31_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1717_right.bind (run row27686Orientation.signs 9 0x637297839830847381738073765387a175a1))).map Grid.toRows)
private def box27686_31_gram1723_run0 : Option (Grid 12) := box27686_31_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1723_run0_eq : (box27686_31_gram1717_right.bind (run row27686Orientation.signs 9 0x637297839830847381738073765387a175a1)) = box27686_31_gram1723_run0 := by decide +kernel

private theorem box27686_31_gram1723_run : box27686_31_gram1717_right.bind (run row27686Orientation.signs 9 0x637297839830847381738073765387a175a1) = box27686_31_gram1723_run0 :=
  box27686_31_gram1723_run0_eq

private def box27686_31_gram1723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1723_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1723_left : Option (Grid 12) := box27686_31_gram1723_leftRows.map Grid.ofRows
private theorem box27686_31_gram1723_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1723_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1723_left := by decide +kernel

private def box27686_31_gram1723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1723_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1723_right : Option (Grid 12) := box27686_31_gram1723_rightRows.map Grid.ofRows
private theorem box27686_31_gram1723_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1723_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1723_right := by decide +kernel

private def box27686_31_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1723_left.bind (run row27686Orientation.signs 27 0x873171949174817497839183817387a19741849098408193807387a140818471903184909174918391738173807387a184a1a4717031))).map Grid.toRows)
private def box27686_31_gram1724_run0 : Option (Grid 12) := box27686_31_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1724_run0_eq : (box27686_31_gram1723_left.bind (run row27686Orientation.signs 27 0x873171949174817497839183817387a19741849098408193807387a140818471903184909174918391738173807387a184a1a4717031)) = box27686_31_gram1724_run0 := by decide +kernel

private theorem box27686_31_gram1724_run : box27686_31_gram1723_left.bind (run row27686Orientation.signs 27 0x873171949174817497839183817387a19741849098408193807387a140818471903184909174918391738173807387a184a1a4717031) = box27686_31_gram1724_run0 :=
  box27686_31_gram1724_run0_eq

def box27686_31_gram1724 : Tree 12 := .close 27 0x873171949174817497839183817387a19741849098408193807387a140818471903184909174918391738173807387a184a1a4717031
private theorem box27686_31_gram1724_checked : box27686_31_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1723_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1724_run (by decide +kernel)

private def box27686_31_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1723_right.bind (run row27686Orientation.signs 4 0x637575a154a1a471))).map Grid.toRows)
private def box27686_31_gram1725_run0 : Option (Grid 12) := box27686_31_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1725_run0_eq : (box27686_31_gram1723_right.bind (run row27686Orientation.signs 4 0x637575a154a1a471)) = box27686_31_gram1725_run0 := by decide +kernel

private theorem box27686_31_gram1725_run : box27686_31_gram1723_right.bind (run row27686Orientation.signs 4 0x637575a154a1a471) = box27686_31_gram1725_run0 :=
  box27686_31_gram1725_run0_eq

private def box27686_31_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1725_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram1725_left : Option (Grid 12) := box27686_31_gram1725_leftRows.map Grid.ofRows
private theorem box27686_31_gram1725_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1725_run0 0 0 3 7 (86676767153146) false = box27686_31_gram1725_left := by decide +kernel

private def box27686_31_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1725_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram1725_right : Option (Grid 12) := box27686_31_gram1725_rightRows.map Grid.ofRows
private theorem box27686_31_gram1725_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1725_run0 0 0 3 7 (86676767153146) true = box27686_31_gram1725_right := by decide +kernel

private def box27686_31_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1725_left.bind (run row27686Orientation.signs 32 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a163878173807376326387763287a163878173763287a163706087b08386738573a27352738173763287a18571637032709830b3a8a983b78391738173a0738073607376536072a37153717031))).map Grid.toRows)
private def box27686_31_gram1726_run0 : Option (Grid 12) := box27686_31_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1726_run0_eq : (box27686_31_gram1725_left.bind (run row27686Orientation.signs 32 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a163878173807376326387763287a163878173763287a163706087b08386738573a27352738173763287a18571637032709830b3a8a983b78391738173a0738073607376536072a37153717031)) = box27686_31_gram1726_run0 := by decide +kernel

private def box27686_31_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1726_run0.bind (run row27686Orientation.signs 32 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a1638781738073763263877632))).map Grid.toRows)
private def box27686_31_gram1726_run32 : Option (Grid 12) := box27686_31_gram1726_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1726_run32_eq : (box27686_31_gram1726_run0.bind (run row27686Orientation.signs 32 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a1638781738073763263877632)) = box27686_31_gram1726_run32 := by decide +kernel

private def box27686_31_gram1726_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1726_run32.bind (run row27686Orientation.signs 3 0xb2976387b586))).map Grid.toRows)
private def box27686_31_gram1726_run64 : Option (Grid 12) := box27686_31_gram1726_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1726_run64_eq : (box27686_31_gram1726_run32.bind (run row27686Orientation.signs 3 0xb2976387b586)) = box27686_31_gram1726_run64 := by decide +kernel

private theorem box27686_31_gram1726_run : box27686_31_gram1725_left.bind (run row27686Orientation.signs 67 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a163878173807376326387763287a163878173763287a163706087b08386738573a27352738173763287a18571637032709830b3a8a983b78391738173a0738073607376536072a37153717031) = box27686_31_gram1726_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a163878173807376326387763287a163878173763287a163706087b08386738573a27352738173763287a18571637032709830b3a8a983b78391738173a0738073607376536072a37153717031 box27686_31_gram1726_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a1638781738073763263877632 box27686_31_gram1726_run32_eq (box27686_31_gram1726_run64_eq))

private def box27686_31_gram1726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1726_run64 0 0 1 10 (47232924770625) false).map Grid.toRows)
private def box27686_31_gram1726_left : Option (Grid 12) := box27686_31_gram1726_leftRows.map Grid.ofRows
private theorem box27686_31_gram1726_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1726_run64 0 0 1 10 (47232924770625) false = box27686_31_gram1726_left := by decide +kernel

private def box27686_31_gram1726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1726_run64 0 0 1 10 (47232924770625) true).map Grid.toRows)
private def box27686_31_gram1726_right : Option (Grid 12) := box27686_31_gram1726_rightRows.map Grid.ofRows
private theorem box27686_31_gram1726_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1726_run64 0 0 1 10 (47232924770625) true = box27686_31_gram1726_right := by decide +kernel

private def box27686_31_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1726_left.bind (run row27686Orientation.signs 26 0x98b0984090b8b0988073b06287a184a14081a45198406087b28585738273527381738073763287a185a175a184a154a1a4718490))).map Grid.toRows)
private def box27686_31_gram1727_run0 : Option (Grid 12) := box27686_31_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1727_run0_eq : (box27686_31_gram1726_left.bind (run row27686Orientation.signs 26 0x98b0984090b8b0988073b06287a184a14081a45198406087b28585738273527381738073763287a185a175a184a154a1a4718490)) = box27686_31_gram1727_run0 := by decide +kernel

private theorem box27686_31_gram1727_run : box27686_31_gram1726_left.bind (run row27686Orientation.signs 26 0x98b0984090b8b0988073b06287a184a14081a45198406087b28585738273527381738073763287a185a175a184a154a1a4718490) = box27686_31_gram1727_run0 :=
  box27686_31_gram1727_run0_eq

def box27686_31_gram1727 : Tree 12 := .close 26 0x98b0984090b8b0988073b06287a184a14081a45198406087b28585738273527381738073763287a185a175a184a154a1a4718490
private theorem box27686_31_gram1727_checked : box27686_31_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1726_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1727_run (by decide +kernel)

private def box27686_31_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1726_right.bind (run row27686Orientation.signs 28 0x9183817387a198b0984090b8b09881738073b06287a184a1408198406087b28585738273527381738073763287a185a175a184a1a4718490))).map Grid.toRows)
private def box27686_31_gram1728_run0 : Option (Grid 12) := box27686_31_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1728_run0_eq : (box27686_31_gram1726_right.bind (run row27686Orientation.signs 28 0x9183817387a198b0984090b8b09881738073b06287a184a1408198406087b28585738273527381738073763287a185a175a184a1a4718490)) = box27686_31_gram1728_run0 := by decide +kernel

private theorem box27686_31_gram1728_run : box27686_31_gram1726_right.bind (run row27686Orientation.signs 28 0x9183817387a198b0984090b8b09881738073b06287a184a1408198406087b28585738273527381738073763287a185a175a184a1a4718490) = box27686_31_gram1728_run0 :=
  box27686_31_gram1728_run0_eq

def box27686_31_gram1728 : Tree 12 := .close 28 0x9183817387a198b0984090b8b09881738073b06287a184a1408198406087b28585738273527381738073763287a185a175a184a1a4718490
private theorem box27686_31_gram1728_checked : box27686_31_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1726_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1728_run (by decide +kernel)

def box27686_31_gram1726 : Tree 12 := .split 67 0xb2976387b586b785978386738573817392537632b78140819541983192a06387b586a9749783b18391838673763285a184a1a0816387763287a163878173807376326387763287a163878173763287a163706087b08386738573a27352738173763287a18571637032709830b3a8a983b78391738173a0738073607376536072a37153717031 1 10 (47232924770625) box27686_31_gram1727 box27686_31_gram1728
private theorem box27686_31_gram1726_checked : box27686_31_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1725_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1726_run box27686_31_gram1726_left_eq box27686_31_gram1726_right_eq box27686_31_gram1727_checked box27686_31_gram1728_checked

private def box27686_31_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1725_right.bind (run row27686Orientation.signs 32 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a271954198319031849063706087b1839183b083857352738173617321738073763287a184a163703270b3a86375a983b783847391738173a073607376536072a37153717031))).map Grid.toRows)
private def box27686_31_gram1729_run0 : Option (Grid 12) := box27686_31_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1729_run0_eq : (box27686_31_gram1725_right.bind (run row27686Orientation.signs 32 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a271954198319031849063706087b1839183b083857352738173617321738073763287a184a163703270b3a86375a983b783847391738173a073607376536072a37153717031)) = box27686_31_gram1729_run0 := by decide +kernel

private def box27686_31_gram1729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1729_run0.bind (run row27686Orientation.signs 21 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a27195419831))).map Grid.toRows)
private def box27686_31_gram1729_run32 : Option (Grid 12) := box27686_31_gram1729_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1729_run32_eq : (box27686_31_gram1729_run0.bind (run row27686Orientation.signs 21 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a27195419831)) = box27686_31_gram1729_run32 := by decide +kernel

private theorem box27686_31_gram1729_run : box27686_31_gram1725_right.bind (run row27686Orientation.signs 53 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a271954198319031849063706087b1839183b083857352738173617321738073763287a184a163703270b3a86375a983b783847391738173a073607376536072a37153717031) = box27686_31_gram1729_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a271954198319031849063706087b1839183b083857352738173617321738073763287a184a163703270b3a86375a983b783847391738173a073607376536072a37153717031 box27686_31_gram1729_run0_eq (box27686_31_gram1729_run32_eq)

private def box27686_31_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1729_run32 0 0 1 10 (47232924770625) false).map Grid.toRows)
private def box27686_31_gram1729_left : Option (Grid 12) := box27686_31_gram1729_leftRows.map Grid.ofRows
private theorem box27686_31_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1729_run32 0 0 1 10 (47232924770625) false = box27686_31_gram1729_left := by decide +kernel

private def box27686_31_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1729_run32 0 0 1 10 (47232924770625) true).map Grid.toRows)
private def box27686_31_gram1729_right : Option (Grid 12) := box27686_31_gram1729_rightRows.map Grid.ofRows
private theorem box27686_31_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1729_run32 0 0 1 10 (47232924770625) true = box27686_31_gram1729_right := by decide +kernel

private def box27686_31_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1729_left.bind (run row27686Orientation.signs 26 0x98b0984090b8b098b062408198316087b285763287a184a1a451b297b586b78563758573827352738173807387a185a175a154a1))).map Grid.toRows)
private def box27686_31_gram1730_run0 : Option (Grid 12) := box27686_31_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1730_run0_eq : (box27686_31_gram1729_left.bind (run row27686Orientation.signs 26 0x98b0984090b8b098b062408198316087b285763287a184a1a451b297b586b78563758573827352738173807387a185a175a154a1)) = box27686_31_gram1730_run0 := by decide +kernel

private theorem box27686_31_gram1730_run : box27686_31_gram1729_left.bind (run row27686Orientation.signs 26 0x98b0984090b8b098b062408198316087b285763287a184a1a451b297b586b78563758573827352738173807387a185a175a154a1) = box27686_31_gram1730_run0 :=
  box27686_31_gram1730_run0_eq

def box27686_31_gram1730 : Tree 12 := .close 26 0x98b0984090b8b098b062408198316087b285763287a184a1a451b297b586b78563758573827352738173807387a185a175a154a1
private theorem box27686_31_gram1730_checked : box27686_31_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1729_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1730_run (by decide +kernel)

private def box27686_31_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1729_right.bind (run row27686Orientation.signs 32 0x9183817387a198b090b8b09881738073b06287a16087b28585738273527381738073763287a185a15371983163a8b297b586b785a675978385738173a65387a185a175a1a371))).map Grid.toRows)
private def box27686_31_gram1731_run0 : Option (Grid 12) := box27686_31_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1731_run0_eq : (box27686_31_gram1729_right.bind (run row27686Orientation.signs 32 0x9183817387a198b090b8b09881738073b06287a16087b28585738273527381738073763287a185a15371983163a8b297b586b785a675978385738173a65387a185a175a1a371)) = box27686_31_gram1731_run0 := by decide +kernel

private def box27686_31_gram1731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1731_run0.bind (run row27686Orientation.signs 3 0x9183817387a1))).map Grid.toRows)
private def box27686_31_gram1731_run32 : Option (Grid 12) := box27686_31_gram1731_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1731_run32_eq : (box27686_31_gram1731_run0.bind (run row27686Orientation.signs 3 0x9183817387a1)) = box27686_31_gram1731_run32 := by decide +kernel

private theorem box27686_31_gram1731_run : box27686_31_gram1729_right.bind (run row27686Orientation.signs 35 0x9183817387a198b090b8b09881738073b06287a16087b28585738273527381738073763287a185a15371983163a8b297b586b785a675978385738173a65387a185a175a1a371) = box27686_31_gram1731_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9183817387a198b090b8b09881738073b06287a16087b28585738273527381738073763287a185a15371983163a8b297b586b785a675978385738173a65387a185a175a1a371 box27686_31_gram1731_run0_eq (box27686_31_gram1731_run32_eq)

def box27686_31_gram1731 : Tree 12 := .close 35 0x9183817387a198b090b8b09881738073b06287a16087b28585738273527381738073763287a185a15371983163a8b297b586b785a675978385738173a65387a185a175a1a371
private theorem box27686_31_gram1731_checked : box27686_31_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1729_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1731_run (by decide +kernel)

def box27686_31_gram1729 : Tree 12 := .split 53 0x86406087b5864081857192a08490864064a5a9749783a6539253763284a1b7814081a671a271954198319031849063706087b1839183b083857352738173617321738073763287a184a163703270b3a86375a983b783847391738173a073607376536072a37153717031 1 10 (47232924770625) box27686_31_gram1730 box27686_31_gram1731
private theorem box27686_31_gram1729_checked : box27686_31_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1725_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1729_run box27686_31_gram1729_left_eq box27686_31_gram1729_right_eq box27686_31_gram1730_checked box27686_31_gram1731_checked

def box27686_31_gram1725 : Tree 12 := .split 4 0x637575a154a1a471 3 7 (86676767153146) box27686_31_gram1726 box27686_31_gram1729
private theorem box27686_31_gram1725_checked : box27686_31_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1723_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1725_run box27686_31_gram1725_left_eq box27686_31_gram1725_right_eq box27686_31_gram1726_checked box27686_31_gram1729_checked

def box27686_31_gram1723 : Tree 12 := .split 9 0x637297839830847381738073765387a175a1 1 7 (-41300402572187) box27686_31_gram1724 box27686_31_gram1725
private theorem box27686_31_gram1723_checked : box27686_31_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1717_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1723_run box27686_31_gram1723_left_eq box27686_31_gram1723_right_eq box27686_31_gram1724_checked box27686_31_gram1725_checked

def box27686_31_gram1717 : Tree 12 := .split 5 0x92733270914343717031 1 10 (41630651223080) box27686_31_gram1718 box27686_31_gram1723
theorem box27686_31_gram1717_checked : box27686_31_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1705_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1717_run box27686_31_gram1717_left_eq box27686_31_gram1717_right_eq box27686_31_gram1718_checked box27686_31_gram1723_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
