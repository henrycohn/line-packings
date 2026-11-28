module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram104_left.bind (run row36647Orientation.signs 3 0x21a5a2656152))).map Grid.toRows)
private def box36647_0_gram105_run0 : Option (Grid 11) := box36647_0_gram105_run0Rows.map Grid.ofRows
private theorem box36647_0_gram105_run0_eq : (box36647_0_gram104_left.bind (run row36647Orientation.signs 3 0x21a5a2656152)) = box36647_0_gram105_run0 := by decide +kernel

private theorem box36647_0_gram105_run : box36647_0_gram104_left.bind (run row36647Orientation.signs 3 0x21a5a2656152) = box36647_0_gram105_run0 :=
  box36647_0_gram105_run0_eq

private def box36647_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram105_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram105_left : Option (Grid 11) := box36647_0_gram105_leftRows.map Grid.ofRows
private theorem box36647_0_gram105_left_eq : splitChild? row36647Orientation.signs box36647_0_gram105_run0 0 0 4 5 (12558258973617) false = box36647_0_gram105_left := by decide +kernel

private def box36647_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram105_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram105_right : Option (Grid 11) := box36647_0_gram105_rightRows.map Grid.ofRows
private theorem box36647_0_gram105_right_eq : splitChild? row36647Orientation.signs box36647_0_gram105_run0 0 0 4 5 (12558258973617) true = box36647_0_gram105_right := by decide +kernel

private def box36647_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram105_left.bind (run row36647Orientation.signs 8 0x605242a6915450626052a451425140515041))).map Grid.toRows)
private def box36647_0_gram106_run0 : Option (Grid 11) := box36647_0_gram106_run0Rows.map Grid.ofRows
private theorem box36647_0_gram106_run0_eq : (box36647_0_gram105_left.bind (run row36647Orientation.signs 8 0x605242a6915450626052a451425140515041)) = box36647_0_gram106_run0 := by decide +kernel

private def box36647_0_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram106_run0.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_0_gram106_run8 : Option (Grid 11) := box36647_0_gram106_run8Rows.map Grid.ofRows
private theorem box36647_0_gram106_run8_eq : (box36647_0_gram106_run0.bind (run row36647Orientation.signs 1 0x6052)) = box36647_0_gram106_run8 := by decide +kernel

private theorem box36647_0_gram106_run : box36647_0_gram105_left.bind (run row36647Orientation.signs 9 0x605242a6915450626052a451425140515041) = box36647_0_gram106_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x605242a6915450626052a451425140515041 box36647_0_gram106_run0_eq (box36647_0_gram106_run8_eq)

private def box36647_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram106_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram106_left : Option (Grid 11) := box36647_0_gram106_leftRows.map Grid.ofRows
private theorem box36647_0_gram106_left_eq : splitChild? row36647Orientation.signs box36647_0_gram106_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram106_left := by decide +kernel

private def box36647_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram106_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram106_right : Option (Grid 11) := box36647_0_gram106_rightRows.map Grid.ofRows
private theorem box36647_0_gram106_right_eq : splitChild? row36647Orientation.signs box36647_0_gram106_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram106_right := by decide +kernel

private def box36647_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram106_left.bind (run row36647Orientation.signs 2 0x86946194))).map Grid.toRows)
private def box36647_0_gram107_run0 : Option (Grid 11) := box36647_0_gram107_run0Rows.map Grid.ofRows
private theorem box36647_0_gram107_run0_eq : (box36647_0_gram106_left.bind (run row36647Orientation.signs 2 0x86946194)) = box36647_0_gram107_run0 := by decide +kernel

private theorem box36647_0_gram107_run : box36647_0_gram106_left.bind (run row36647Orientation.signs 2 0x86946194) = box36647_0_gram107_run0 :=
  box36647_0_gram107_run0_eq

private def box36647_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram107_run0 0 0 5 6 (155628454705762) false).map Grid.toRows)
private def box36647_0_gram107_left : Option (Grid 11) := box36647_0_gram107_leftRows.map Grid.ofRows
private theorem box36647_0_gram107_left_eq : splitChild? row36647Orientation.signs box36647_0_gram107_run0 0 0 5 6 (155628454705762) false = box36647_0_gram107_left := by decide +kernel

private def box36647_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram107_run0 0 0 5 6 (155628454705762) true).map Grid.toRows)
private def box36647_0_gram107_right : Option (Grid 11) := box36647_0_gram107_rightRows.map Grid.ofRows
private theorem box36647_0_gram107_right_eq : splitChild? row36647Orientation.signs box36647_0_gram107_run0 0 0 5 6 (155628454705762) true = box36647_0_gram107_right := by decide +kernel

private def box36647_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram107_left.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a681a6806586546052506185a6216586a461949154615221a6a465a26542659564))).map Grid.toRows)
private def box36647_0_gram108_run0 : Option (Grid 11) := box36647_0_gram108_run0Rows.map Grid.ofRows
private theorem box36647_0_gram108_run0_eq : (box36647_0_gram107_left.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a681a6806586546052506185a6216586a461949154615221a6a465a26542659564)) = box36647_0_gram108_run0 := by decide +kernel

private def box36647_0_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram108_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a681a6806586546052506185a6216586a4))).map Grid.toRows)
private def box36647_0_gram108_run8 : Option (Grid 11) := box36647_0_gram108_run8Rows.map Grid.ofRows
private theorem box36647_0_gram108_run8_eq : (box36647_0_gram108_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821085a682a681a6806586546052506185a6216586a4)) = box36647_0_gram108_run8 := by decide +kernel

private def box36647_0_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram108_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821085a682a6))).map Grid.toRows)
private def box36647_0_gram108_run16 : Option (Grid 11) := box36647_0_gram108_run16Rows.map Grid.ofRows
private theorem box36647_0_gram108_run16_eq : (box36647_0_gram108_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821085a682a6)) = box36647_0_gram108_run16 := by decide +kernel

private theorem box36647_0_gram108_run : box36647_0_gram107_left.bind (run row36647Orientation.signs 23 0x5084504240818120821085a682a681a6806586546052506185a6216586a461949154615221a6a465a26542659564) = box36647_0_gram108_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x5084504240818120821085a682a681a6806586546052506185a6216586a461949154615221a6a465a26542659564 box36647_0_gram108_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x5084504240818120821085a682a681a6806586546052506185a6216586a4 box36647_0_gram108_run8_eq (box36647_0_gram108_run16_eq))

def box36647_0_gram108 : Tree 11 := .close 23 0x5084504240818120821085a682a681a6806586546052506185a6216586a461949154615221a6a465a26542659564
private theorem box36647_0_gram108_checked : box36647_0_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram107_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram108_run (by decide +kernel)

private def box36647_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram107_right.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a68654605295a685a686a421a5a465a265))).map Grid.toRows)
private def box36647_0_gram109_run0 : Option (Grid 11) := box36647_0_gram109_run0Rows.map Grid.ofRows
private theorem box36647_0_gram109_run0_eq : (box36647_0_gram107_right.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a68654605295a685a686a421a5a465a265)) = box36647_0_gram109_run0 := by decide +kernel

private def box36647_0_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram109_run0.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a6))).map Grid.toRows)
private def box36647_0_gram109_run8 : Option (Grid 11) := box36647_0_gram109_run8Rows.map Grid.ofRows
private theorem box36647_0_gram109_run8_eq : (box36647_0_gram109_run0.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a6)) = box36647_0_gram109_run8 := by decide +kernel

private def box36647_0_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram109_run8.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a680658654))).map Grid.toRows)
private def box36647_0_gram109_run16 : Option (Grid 11) := box36647_0_gram109_run16Rows.map Grid.ofRows
private theorem box36647_0_gram109_run16_eq : (box36647_0_gram109_run8.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a680658654)) = box36647_0_gram109_run16 := by decide +kernel

private def box36647_0_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram109_run16.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a9865086806550849854805450626052))).map Grid.toRows)
private def box36647_0_gram109_run24 : Option (Grid 11) := box36647_0_gram109_run24Rows.map Grid.ofRows
private theorem box36647_0_gram109_run24_eq : (box36647_0_gram109_run16.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6a9865086806550849854805450626052)) = box36647_0_gram109_run24 := by decide +kernel

private def box36647_0_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram109_run24.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6))).map Grid.toRows)
private def box36647_0_gram109_run32 : Option (Grid 11) := box36647_0_gram109_run32Rows.map Grid.ofRows
private theorem box36647_0_gram109_run32_eq : (box36647_0_gram109_run24.bind (run row36647Orientation.signs 8 0x508285625062865280526052856086508520821082a981a6)) = box36647_0_gram109_run32 := by decide +kernel

private def box36647_0_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram109_run32.bind (run row36647Orientation.signs 4 0x5082856250628652))).map Grid.toRows)
private def box36647_0_gram109_run40 : Option (Grid 11) := box36647_0_gram109_run40Rows.map Grid.ofRows
private theorem box36647_0_gram109_run40_eq : (box36647_0_gram109_run32.bind (run row36647Orientation.signs 4 0x5082856250628652)) = box36647_0_gram109_run40 := by decide +kernel

private theorem box36647_0_gram109_run : box36647_0_gram107_right.bind (run row36647Orientation.signs 44 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a68654605295a685a686a421a5a465a265) = box36647_0_gram109_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a68654605295a685a686a421a5a465a265 box36647_0_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a6 box36647_0_gram109_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a680658654 box36647_0_gram109_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x508285625062865280526052856086508520821082a981a6a9865086806550849854805450626052 box36647_0_gram109_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x508285625062865280526052856086508520821082a981a6 box36647_0_gram109_run32_eq (box36647_0_gram109_run40_eq)))))

def box36647_0_gram109 : Tree 11 := .close 44 0x508285625062865280526052856086508520821082a981a6a98650868065508498548054506260529586508498548654805485a68065865485a682a68654405185a68654506285a68654605295a685a686a421a5a465a265
private theorem box36647_0_gram109_checked : box36647_0_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram107_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram109_run (by decide +kernel)

def box36647_0_gram107 : Tree 11 := .split 2 0x86946194 5 6 (155628454705762) box36647_0_gram108 box36647_0_gram109
private theorem box36647_0_gram107_checked : box36647_0_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram106_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram107_run box36647_0_gram107_left_eq box36647_0_gram107_right_eq box36647_0_gram108_checked box36647_0_gram109_checked

private def box36647_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram106_right.bind (run row36647Orientation.signs 8 0x61522165615221a6619491546152a46542659564))).map Grid.toRows)
private def box36647_0_gram110_run0 : Option (Grid 11) := box36647_0_gram110_run0Rows.map Grid.ofRows
private theorem box36647_0_gram110_run0_eq : (box36647_0_gram106_right.bind (run row36647Orientation.signs 8 0x61522165615221a6619491546152a46542659564)) = box36647_0_gram110_run0 := by decide +kernel

private def box36647_0_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram110_run0.bind (run row36647Orientation.signs 2 0x61522165))).map Grid.toRows)
private def box36647_0_gram110_run8 : Option (Grid 11) := box36647_0_gram110_run8Rows.map Grid.ofRows
private theorem box36647_0_gram110_run8_eq : (box36647_0_gram110_run0.bind (run row36647Orientation.signs 2 0x61522165)) = box36647_0_gram110_run8 := by decide +kernel

private theorem box36647_0_gram110_run : box36647_0_gram106_right.bind (run row36647Orientation.signs 10 0x61522165615221a6619491546152a46542659564) = box36647_0_gram110_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x61522165615221a6619491546152a46542659564 box36647_0_gram110_run0_eq (box36647_0_gram110_run8_eq)

private def box36647_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram110_run8 0 0 4 6 (-155628454705763) false).map Grid.toRows)
private def box36647_0_gram110_left : Option (Grid 11) := box36647_0_gram110_leftRows.map Grid.ofRows
private theorem box36647_0_gram110_left_eq : splitChild? row36647Orientation.signs box36647_0_gram110_run8 0 0 4 6 (-155628454705763) false = box36647_0_gram110_left := by decide +kernel

private def box36647_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram110_run8 0 0 4 6 (-155628454705763) true).map Grid.toRows)
private def box36647_0_gram110_right : Option (Grid 11) := box36647_0_gram110_rightRows.map Grid.ofRows
private theorem box36647_0_gram110_right_eq : splitChild? row36647Orientation.signs box36647_0_gram110_run8 0 0 4 6 (-155628454705763) true = box36647_0_gram110_right := by decide +kernel

private def box36647_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram110_left.bind (run row36647Orientation.signs 8 0x10525042428140812180812082108254806185a681a68065819491648654615285a682a6216586a48694619498649164))).map Grid.toRows)
private def box36647_0_gram111_run0 : Option (Grid 11) := box36647_0_gram111_run0Rows.map Grid.ofRows
private theorem box36647_0_gram111_run0_eq : (box36647_0_gram110_left.bind (run row36647Orientation.signs 8 0x10525042428140812180812082108254806185a681a68065819491648654615285a682a6216586a48694619498649164)) = box36647_0_gram111_run0 := by decide +kernel

private def box36647_0_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram111_run0.bind (run row36647Orientation.signs 8 0x10525042428140812180812082108254806185a681a680658194916486546152))).map Grid.toRows)
private def box36647_0_gram111_run8 : Option (Grid 11) := box36647_0_gram111_run8Rows.map Grid.ofRows
private theorem box36647_0_gram111_run8_eq : (box36647_0_gram111_run0.bind (run row36647Orientation.signs 8 0x10525042428140812180812082108254806185a681a680658194916486546152)) = box36647_0_gram111_run8 := by decide +kernel

private def box36647_0_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram111_run8.bind (run row36647Orientation.signs 8 0x10525042428140812180812082108254))).map Grid.toRows)
private def box36647_0_gram111_run16 : Option (Grid 11) := box36647_0_gram111_run16Rows.map Grid.ofRows
private theorem box36647_0_gram111_run16_eq : (box36647_0_gram111_run8.bind (run row36647Orientation.signs 8 0x10525042428140812180812082108254)) = box36647_0_gram111_run16 := by decide +kernel

private theorem box36647_0_gram111_run : box36647_0_gram110_left.bind (run row36647Orientation.signs 24 0x10525042428140812180812082108254806185a681a68065819491648654615285a682a6216586a48694619498649164) = box36647_0_gram111_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x10525042428140812180812082108254806185a681a68065819491648654615285a682a6216586a48694619498649164 box36647_0_gram111_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x10525042428140812180812082108254806185a681a680658194916486546152 box36647_0_gram111_run8_eq (box36647_0_gram111_run16_eq))

def box36647_0_gram111 : Tree 11 := .close 24 0x10525042428140812180812082108254806185a681a68065819491648654615285a682a6216586a48694619498649164
private theorem box36647_0_gram111_checked : box36647_0_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram110_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram111_run (by decide +kernel)

private def box36647_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram110_right.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a4654265216586a481946194986495649164))).map Grid.toRows)
private def box36647_0_gram112_run0 : Option (Grid 11) := box36647_0_gram112_run0Rows.map Grid.ofRows
private theorem box36647_0_gram112_run0_eq : (box36647_0_gram110_right.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a4654265216586a481946194986495649164)) = box36647_0_gram112_run0 := by decide +kernel

private def box36647_0_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram112_run0.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a465))).map Grid.toRows)
private def box36647_0_gram112_run8 : Option (Grid 11) := box36647_0_gram112_run8Rows.map Grid.ofRows
private theorem box36647_0_gram112_run8_eq : (box36647_0_gram112_run0.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a465)) = box36647_0_gram112_run8 := by decide +kernel

private def box36647_0_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram112_run8.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964))).map Grid.toRows)
private def box36647_0_gram112_run16 : Option (Grid 11) := box36647_0_gram112_run16Rows.map Grid.ofRows
private theorem box36647_0_gram112_run16_eq : (box36647_0_gram112_run8.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964)) = box36647_0_gram112_run16 := by decide +kernel

private def box36647_0_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram112_run16.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a1506190418210))).map Grid.toRows)
private def box36647_0_gram112_run24 : Option (Grid 11) := box36647_0_gram112_run24Rows.map Grid.ofRows
private theorem box36647_0_gram112_run24_eq : (box36647_0_gram112_run16.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a9649864a4828562605286a1506190418210)) = box36647_0_gram112_run24 := by decide +kernel

private def box36647_0_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram112_run24.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a964))).map Grid.toRows)
private def box36647_0_gram112_run32 : Option (Grid 11) := box36647_0_gram112_run32Rows.map Grid.ofRows
private theorem box36647_0_gram112_run32_eq : (box36647_0_gram112_run24.bind (run row36647Orientation.signs 8 0x821082a981a992a88096928686a5a964)) = box36647_0_gram112_run32 := by decide +kernel

private theorem box36647_0_gram112_run : box36647_0_gram110_right.bind (run row36647Orientation.signs 40 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a4654265216586a481946194986495649164) = box36647_0_gram112_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a4654265216586a481946194986495649164 box36647_0_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a465 box36647_0_gram112_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964 box36647_0_gram112_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x821082a981a992a88096928686a5a9649864a4828562605286a1506190418210 box36647_0_gram112_run24_eq (box36647_0_gram112_run32_eq))))

def box36647_0_gram112 : Tree 11 := .close 40 0x821082a981a992a88096928686a5a9649864a4828562605286a150619041821082a981a985a692a682a680968194a964986491649254615286a140519041a4654265216586a481946194986495649164
private theorem box36647_0_gram112_checked : box36647_0_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram112_run (by decide +kernel)

def box36647_0_gram110 : Tree 11 := .split 10 0x61522165615221a6619491546152a46542659564 4 6 (-155628454705763) box36647_0_gram111 box36647_0_gram112
private theorem box36647_0_gram110_checked : box36647_0_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram106_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram110_run box36647_0_gram110_left_eq box36647_0_gram110_right_eq box36647_0_gram111_checked box36647_0_gram112_checked

def box36647_0_gram106 : Tree 11 := .split 9 0x605242a6915450626052a451425140515041 4 6 (-168634836135958) box36647_0_gram107 box36647_0_gram110
private theorem box36647_0_gram106_checked : box36647_0_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram105_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram106_run box36647_0_gram106_left_eq box36647_0_gram106_right_eq box36647_0_gram107_checked box36647_0_gram110_checked

private theorem box36647_0_gram113_run : box36647_0_gram105_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram105_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram105_right

private def box36647_0_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram105_right 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram113_left : Option (Grid 11) := box36647_0_gram113_leftRows.map Grid.ofRows
private theorem box36647_0_gram113_left_eq : splitChild? row36647Orientation.signs box36647_0_gram105_right 0 0 4 6 (-168634836135958) false = box36647_0_gram113_left := by decide +kernel

private def box36647_0_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram105_right 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram113_right : Option (Grid 11) := box36647_0_gram113_rightRows.map Grid.ofRows
private theorem box36647_0_gram113_right_eq : splitChild? row36647Orientation.signs box36647_0_gram105_right 0 0 4 6 (-168634836135958) true = box36647_0_gram113_right := by decide +kernel

private def box36647_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram113_left.bind (run row36647Orientation.signs 7 0x429692a6a96482a6a49686949864))).map Grid.toRows)
private def box36647_0_gram114_run0 : Option (Grid 11) := box36647_0_gram114_run0Rows.map Grid.ofRows
private theorem box36647_0_gram114_run0_eq : (box36647_0_gram113_left.bind (run row36647Orientation.signs 7 0x429692a6a96482a6a49686949864)) = box36647_0_gram114_run0 := by decide +kernel

private theorem box36647_0_gram114_run : box36647_0_gram113_left.bind (run row36647Orientation.signs 7 0x429692a6a96482a6a49686949864) = box36647_0_gram114_run0 :=
  box36647_0_gram114_run0_eq

private def box36647_0_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram114_run0 0 0 4 5 (25564640403812) false).map Grid.toRows)
private def box36647_0_gram114_left : Option (Grid 11) := box36647_0_gram114_leftRows.map Grid.ofRows
private theorem box36647_0_gram114_left_eq : splitChild? row36647Orientation.signs box36647_0_gram114_run0 0 0 4 5 (25564640403812) false = box36647_0_gram114_left := by decide +kernel

private def box36647_0_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram114_run0 0 0 4 5 (25564640403812) true).map Grid.toRows)
private def box36647_0_gram114_right : Option (Grid 11) := box36647_0_gram114_rightRows.map Grid.ofRows
private theorem box36647_0_gram114_right_eq : splitChild? row36647Orientation.signs box36647_0_gram114_run0 0 0 4 5 (25564640403812) true = box36647_0_gram114_right := by decide +kernel

private def box36647_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram114_left.bind (run row36647Orientation.signs 4 0x6194915495644051))).map Grid.toRows)
private def box36647_0_gram115_run0 : Option (Grid 11) := box36647_0_gram115_run0Rows.map Grid.ofRows
private theorem box36647_0_gram115_run0_eq : (box36647_0_gram114_left.bind (run row36647Orientation.signs 4 0x6194915495644051)) = box36647_0_gram115_run0 := by decide +kernel

private theorem box36647_0_gram115_run : box36647_0_gram114_left.bind (run row36647Orientation.signs 4 0x6194915495644051) = box36647_0_gram115_run0 :=
  box36647_0_gram115_run0_eq

private def box36647_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram115_run0 0 0 5 6 (155628454705762) false).map Grid.toRows)
private def box36647_0_gram115_left : Option (Grid 11) := box36647_0_gram115_leftRows.map Grid.ofRows
private theorem box36647_0_gram115_left_eq : splitChild? row36647Orientation.signs box36647_0_gram115_run0 0 0 5 6 (155628454705762) false = box36647_0_gram115_left := by decide +kernel

private def box36647_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram115_run0 0 0 5 6 (155628454705762) true).map Grid.toRows)
private def box36647_0_gram115_right : Option (Grid 11) := box36647_0_gram115_rightRows.map Grid.ofRows
private theorem box36647_0_gram115_right_eq : splitChild? row36647Orientation.signs box36647_0_gram115_run0 0 0 5 6 (155628454705762) true = box36647_0_gram115_right := by decide +kernel

private def box36647_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram115_left.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194956464526152425121a6a465a2654265))).map Grid.toRows)
private def box36647_0_gram116_run0 : Option (Grid 11) := box36647_0_gram116_run0Rows.map Grid.ofRows
private theorem box36647_0_gram116_run0_eq : (box36647_0_gram115_left.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194956464526152425121a6a465a2654265)) = box36647_0_gram116_run0 := by decide +kernel

private def box36647_0_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram116_run0.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194))).map Grid.toRows)
private def box36647_0_gram116_run8 : Option (Grid 11) := box36647_0_gram116_run8Rows.map Grid.ofRows
private theorem box36647_0_gram116_run8_eq : (box36647_0_gram116_run0.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194)) = box36647_0_gram116_run8 := by decide +kernel

private def box36647_0_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram116_run8.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a985a681a6a98680656194985486549154))).map Grid.toRows)
private def box36647_0_gram116_run16 : Option (Grid 11) := box36647_0_gram116_run16Rows.map Grid.ofRows
private theorem box36647_0_gram116_run16_eq : (box36647_0_gram116_run8.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a985a681a6a98680656194985486549154)) = box36647_0_gram116_run16 := by decide +kernel

private def box36647_0_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram116_run16.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a9))).map Grid.toRows)
private def box36647_0_gram116_run24 : Option (Grid 11) := box36647_0_gram116_run24Rows.map Grid.ofRows
private theorem box36647_0_gram116_run24_eq : (box36647_0_gram116_run16.bind (run row36647Orientation.signs 8 0x805450424081405150218120821082a9)) = box36647_0_gram116_run24 := by decide +kernel

private theorem box36647_0_gram116_run : box36647_0_gram115_left.bind (run row36647Orientation.signs 32 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194956464526152425121a6a465a2654265) = box36647_0_gram116_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194956464526152425121a6a465a2654265 box36647_0_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194 box36647_0_gram116_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x805450424081405150218120821082a985a681a6a98680656194985486549154 box36647_0_gram116_run16_eq (box36647_0_gram116_run24_eq)))

def box36647_0_gram116 : Tree 11 := .close 32 0x805450424081405150218120821082a985a681a6a9868065619498548654915421546052506185a6216586a486946194956464526152425121a6a465a2654265
private theorem box36647_0_gram116_checked : box36647_0_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram115_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram116_run (by decide +kernel)

private def box36647_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram115_right.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a5426561949154a7526152a05242a6a465a2659564))).map Grid.toRows)
private def box36647_0_gram117_run0 : Option (Grid 11) := box36647_0_gram117_run0Rows.map Grid.ofRows
private theorem box36647_0_gram117_run0_eq : (box36647_0_gram115_right.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a5426561949154a7526152a05242a6a465a2659564)) = box36647_0_gram117_run0 := by decide +kernel

private def box36647_0_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a542656194))).map Grid.toRows)
private def box36647_0_gram117_run8 : Option (Grid 11) := box36647_0_gram117_run8Rows.map Grid.ofRows
private theorem box36647_0_gram117_run8_eq : (box36647_0_gram117_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a542656194)) = box36647_0_gram117_run8 := by decide +kernel

private def box36647_0_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run8.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a661949254915495629254))).map Grid.toRows)
private def box36647_0_gram117_run16 : Option (Grid 11) := box36647_0_gram117_run16Rows.map Grid.ofRows
private theorem box36647_0_gram117_run16_eq : (box36647_0_gram117_run8.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a661949254915495629254)) = box36647_0_gram117_run16 := by decide +kernel

private def box36647_0_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run16.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562))).map Grid.toRows)
private def box36647_0_gram117_run24 : Option (Grid 11) := box36647_0_gram117_run24Rows.map Grid.ofRows
private theorem box36647_0_gram117_run24_eq : (box36647_0_gram117_run16.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562)) = box36647_0_gram117_run24 := by decide +kernel

private def box36647_0_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run24.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a0215021312032106194985492549154215495626152))).map Grid.toRows)
private def box36647_0_gram117_run32 : Option (Grid 11) := box36647_0_gram117_run32Rows.map Grid.ofRows
private theorem box36647_0_gram117_run32_eq : (box36647_0_gram117_run24.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a0215021312032106194985492549154215495626152)) = box36647_0_gram117_run32 := by decide +kernel

private def box36647_0_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run32.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a02150213120))).map Grid.toRows)
private def box36647_0_gram117_run40 : Option (Grid 11) := box36647_0_gram117_run40Rows.map Grid.ofRows
private theorem box36647_0_gram117_run40_eq : (box36647_0_gram117_run32.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a02150213120)) = box36647_0_gram117_run40 := by decide +kernel

private def box36647_0_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run40.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154))).map Grid.toRows)
private def box36647_0_gram117_run48 : Option (Grid 11) := box36647_0_gram117_run48Rows.map Grid.ofRows
private theorem box36647_0_gram117_run48_eq : (box36647_0_gram117_run40.bind (run row36647Orientation.signs 8 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154)) = box36647_0_gram117_run48 := by decide +kernel

private def box36647_0_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram117_run48.bind (run row36647Orientation.signs 7 0x914090a840a8a49898548054a083))).map Grid.toRows)
private def box36647_0_gram117_run56 : Option (Grid 11) := box36647_0_gram117_run56Rows.map Grid.ofRows
private theorem box36647_0_gram117_run56_eq : (box36647_0_gram117_run48.bind (run row36647Orientation.signs 7 0x914090a840a8a49898548054a083)) = box36647_0_gram117_run56 := by decide +kernel

private theorem box36647_0_gram117_run : box36647_0_gram115_right.bind (run row36647Orientation.signs 63 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a5426561949154a7526152a05242a6a465a2659564) = box36647_0_gram117_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a5426561949154a7526152a05242a6a465a2659564 box36647_0_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a542656194 box36647_0_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a661949254915495629254 box36647_0_gram117_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562 box36647_0_gram117_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a0215021312032106194985492549154215495626152 box36647_0_gram117_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a02150213120 box36647_0_gram117_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154 box36647_0_gram117_run48_eq (box36647_0_gram117_run56_eq)))))))

def box36647_0_gram117 : Tree 11 := .close 63 0x914090a840a8a49898548054a083a9618041a3213120321085a981a99154905495626152a9614051a021502131203210619498549254915421549562615231202165619492549154956292549562425185a621a66194925491549562925461524251904121a6927676a5426561949154a7526152a05242a6a465a2659564
private theorem box36647_0_gram117_checked : box36647_0_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram117_run (by decide +kernel)

def box36647_0_gram115 : Tree 11 := .split 4 0x6194915495644051 5 6 (155628454705762) box36647_0_gram116 box36647_0_gram117
private theorem box36647_0_gram115_checked : box36647_0_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram114_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram115_run box36647_0_gram115_left_eq box36647_0_gram115_right_eq box36647_0_gram116_checked box36647_0_gram117_checked

private def box36647_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram114_right.bind (run row36647Orientation.signs 8 0x42969254429692a161949154956442514051))).map Grid.toRows)
private def box36647_0_gram118_run0 : Option (Grid 11) := box36647_0_gram118_run0Rows.map Grid.ofRows
private theorem box36647_0_gram118_run0_eq : (box36647_0_gram114_right.bind (run row36647Orientation.signs 8 0x42969254429692a161949154956442514051)) = box36647_0_gram118_run0 := by decide +kernel

private def box36647_0_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram118_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_0_gram118_run8 : Option (Grid 11) := box36647_0_gram118_run8Rows.map Grid.ofRows
private theorem box36647_0_gram118_run8_eq : (box36647_0_gram118_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_0_gram118_run8 := by decide +kernel

private theorem box36647_0_gram118_run : box36647_0_gram114_right.bind (run row36647Orientation.signs 9 0x42969254429692a161949154956442514051) = box36647_0_gram118_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x42969254429692a161949154956442514051 box36647_0_gram118_run0_eq (box36647_0_gram118_run8_eq)

private def box36647_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram118_run8 0 0 5 6 (155628454705762) false).map Grid.toRows)
private def box36647_0_gram118_left : Option (Grid 11) := box36647_0_gram118_leftRows.map Grid.ofRows
private theorem box36647_0_gram118_left_eq : splitChild? row36647Orientation.signs box36647_0_gram118_run8 0 0 5 6 (155628454705762) false = box36647_0_gram118_left := by decide +kernel

private def box36647_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram118_run8 0 0 5 6 (155628454705762) true).map Grid.toRows)
private def box36647_0_gram118_right : Option (Grid 11) := box36647_0_gram118_rightRows.map Grid.ofRows
private theorem box36647_0_gram118_right_eq : splitChild? row36647Orientation.signs box36647_0_gram118_run8 0 0 5 6 (155628454705762) true = box36647_0_gram118_right := by decide +kernel

private def box36647_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram118_left.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062a4526452425185a621a6a465a2654265))).map Grid.toRows)
private def box36647_0_gram119_run0 : Option (Grid 11) := box36647_0_gram119_run0Rows.map Grid.ofRows
private theorem box36647_0_gram119_run0_eq : (box36647_0_gram118_left.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062a4526452425185a621a6a465a2654265)) = box36647_0_gram119_run0 := by decide +kernel

private def box36647_0_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram119_run0.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062))).map Grid.toRows)
private def box36647_0_gram119_run8 : Option (Grid 11) := box36647_0_gram119_run8Rows.map Grid.ofRows
private theorem box36647_0_gram119_run8_eq : (box36647_0_gram119_run0.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062)) = box36647_0_gram119_run8 := by decide +kernel

private def box36647_0_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram119_run8.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6))).map Grid.toRows)
private def box36647_0_gram119_run16 : Option (Grid 11) := box36647_0_gram119_run16Rows.map Grid.ofRows
private theorem box36647_0_gram119_run16_eq : (box36647_0_gram119_run8.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6)) = box36647_0_gram119_run16 := by decide +kernel

private def box36647_0_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram119_run16.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a165806598548654615461526052))).map Grid.toRows)
private def box36647_0_gram119_run24 : Option (Grid 11) := box36647_0_gram119_run24Rows.map Grid.ofRows
private theorem box36647_0_gram119_run24_eq : (box36647_0_gram119_run16.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a165806598548654615461526052)) = box36647_0_gram119_run24 := by decide +kernel

private def box36647_0_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram119_run24.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a6))).map Grid.toRows)
private def box36647_0_gram119_run32 : Option (Grid 11) := box36647_0_gram119_run32Rows.map Grid.ofRows
private theorem box36647_0_gram119_run32_eq : (box36647_0_gram119_run24.bind (run row36647Orientation.signs 8 0xa054a083a48250828542a34240818041a32131208210321082a985a681a6)) = box36647_0_gram119_run32 := by decide +kernel

private def box36647_0_gram119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram119_run32.bind (run row36647Orientation.signs 7 0xa054a083a48250828542a3424081))).map Grid.toRows)
private def box36647_0_gram119_run40 : Option (Grid 11) := box36647_0_gram119_run40Rows.map Grid.ofRows
private theorem box36647_0_gram119_run40_eq : (box36647_0_gram119_run32.bind (run row36647Orientation.signs 7 0xa054a083a48250828542a3424081)) = box36647_0_gram119_run40 := by decide +kernel

private theorem box36647_0_gram119_run : box36647_0_gram118_left.bind (run row36647Orientation.signs 47 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062a4526452425185a621a6a465a2654265) = box36647_0_gram119_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062a4526452425185a621a6a465a2654265 box36647_0_gram119_run0_eq (run_from_eq row36647Orientation.signs 8 31 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062 box36647_0_gram119_run8_eq (run_from_eq row36647Orientation.signs 8 23 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6 box36647_0_gram119_run16_eq (run_from_eq row36647Orientation.signs 8 15 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a165806598548654615461526052 box36647_0_gram119_run24_eq (run_from_eq row36647Orientation.signs 8 7 0xa054a083a48250828542a34240818041a32131208210321082a985a681a6 box36647_0_gram119_run32_eq (box36647_0_gram119_run40_eq)))))

def box36647_0_gram119 : Tree 11 := .close 47 0xa054a083a48250828542a34240818041a32131208210321082a985a681a686a5a16580659854865461546152605240518541a0215021312081a943a885a6a46586a48694a964956498542154a062a4526452425185a621a6a465a2654265
private theorem box36647_0_gram119_checked : box36647_0_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram118_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram119_run (by decide +kernel)

private def box36647_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram118_right.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154a752a4526152425121a5a26542659564))).map Grid.toRows)
private def box36647_0_gram120_run0 : Option (Grid 11) := box36647_0_gram120_run0Rows.map Grid.ofRows
private theorem box36647_0_gram120_run0_eq : (box36647_0_gram118_right.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154a752a4526152425121a5a26542659564)) = box36647_0_gram120_run0 := by decide +kernel

private def box36647_0_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram120_run0.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154))).map Grid.toRows)
private def box36647_0_gram120_run8 : Option (Grid 11) := box36647_0_gram120_run8Rows.map Grid.ofRows
private theorem box36647_0_gram120_run8_eq : (box36647_0_gram120_run0.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154)) = box36647_0_gram120_run8 := by decide +kernel

private def box36647_0_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram120_run8.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a9))).map Grid.toRows)
private def box36647_0_gram120_run16 : Option (Grid 11) := box36647_0_gram120_run16Rows.map Grid.ofRows
private theorem box36647_0_gram120_run16_eq : (box36647_0_gram120_run8.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a9)) = box36647_0_gram120_run16 := by decide +kernel

private def box36647_0_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram120_run16.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154))).map Grid.toRows)
private def box36647_0_gram120_run24 : Option (Grid 11) := box36647_0_gram120_run24Rows.map Grid.ofRows
private theorem box36647_0_gram120_run24_eq : (box36647_0_gram120_run16.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154)) = box36647_0_gram120_run24 := by decide +kernel

private def box36647_0_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram120_run24.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041))).map Grid.toRows)
private def box36647_0_gram120_run32 : Option (Grid 11) := box36647_0_gram120_run32Rows.map Grid.ofRows
private theorem box36647_0_gram120_run32_eq : (box36647_0_gram120_run24.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a94296985492548154215480549562a96140518041)) = box36647_0_gram120_run32 := by decide +kernel

private def box36647_0_gram120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram120_run32.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a942969854))).map Grid.toRows)
private def box36647_0_gram120_run40 : Option (Grid 11) := box36647_0_gram120_run40Rows.map Grid.ofRows
private theorem box36647_0_gram120_run40_eq : (box36647_0_gram120_run32.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a942969854)) = box36647_0_gram120_run40 := by decide +kernel

private def box36647_0_gram120_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram120_run40.bind (run row36647Orientation.signs 2 0x10828042))).map Grid.toRows)
private def box36647_0_gram120_run48 : Option (Grid 11) := box36647_0_gram120_run48Rows.map Grid.ofRows
private theorem box36647_0_gram120_run48_eq : (box36647_0_gram120_run40.bind (run row36647Orientation.signs 2 0x10828042)) = box36647_0_gram120_run48 := by decide +kernel

private theorem box36647_0_gram120_run : box36647_0_gram118_right.bind (run row36647Orientation.signs 50 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154a752a4526152425121a5a26542659564) = box36647_0_gram120_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154a752a4526152425121a5a26542659564 box36647_0_gram120_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154 box36647_0_gram120_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a9 box36647_0_gram120_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154 box36647_0_gram120_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x108280424081405150218120821082a94296985492548154215480549562a96140518041 box36647_0_gram120_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x108280424081405150218120821082a942969854 box36647_0_gram120_run40_eq (box36647_0_gram120_run48_eq))))))

def box36647_0_gram120 : Tree 11 := .close 50 0x108280424081405150218120821082a94296985492548154215480549562a96140518041502185a981a942966194985492549154215495626152954292a1a961425121a985a64296927676a56194a96492549154a752a4526152425121a5a26542659564
private theorem box36647_0_gram120_checked : box36647_0_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram118_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram120_run (by decide +kernel)

def box36647_0_gram118 : Tree 11 := .split 9 0x42969254429692a161949154956442514051 5 6 (155628454705762) box36647_0_gram119 box36647_0_gram120
private theorem box36647_0_gram118_checked : box36647_0_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram114_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram118_run box36647_0_gram118_left_eq box36647_0_gram118_right_eq box36647_0_gram119_checked box36647_0_gram120_checked

def box36647_0_gram114 : Tree 11 := .split 7 0x429692a6a96482a6a49686949864 4 5 (25564640403812) box36647_0_gram115 box36647_0_gram118
private theorem box36647_0_gram114_checked : box36647_0_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram113_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram114_run box36647_0_gram114_left_eq box36647_0_gram114_right_eq box36647_0_gram115_checked box36647_0_gram118_checked

private def box36647_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram113_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_0_gram121_run0 : Option (Grid 11) := box36647_0_gram121_run0Rows.map Grid.ofRows
private theorem box36647_0_gram121_run0_eq : (box36647_0_gram113_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_0_gram121_run0 := by decide +kernel

private theorem box36647_0_gram121_run : box36647_0_gram113_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_0_gram121_run0 :=
  box36647_0_gram121_run0_eq

private def box36647_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram121_run0 0 0 4 5 (25564640403812) false).map Grid.toRows)
private def box36647_0_gram121_left : Option (Grid 11) := box36647_0_gram121_leftRows.map Grid.ofRows
private theorem box36647_0_gram121_left_eq : splitChild? row36647Orientation.signs box36647_0_gram121_run0 0 0 4 5 (25564640403812) false = box36647_0_gram121_left := by decide +kernel

private def box36647_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram121_run0 0 0 4 5 (25564640403812) true).map Grid.toRows)
private def box36647_0_gram121_right : Option (Grid 11) := box36647_0_gram121_rightRows.map Grid.ofRows
private theorem box36647_0_gram121_right_eq : splitChild? row36647Orientation.signs box36647_0_gram121_run0 0 0 4 5 (25564640403812) true = box36647_0_gram121_right := by decide +kernel

private def box36647_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram121_left.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561949154))).map Grid.toRows)
private def box36647_0_gram122_run0 : Option (Grid 11) := box36647_0_gram122_run0Rows.map Grid.ofRows
private theorem box36647_0_gram122_run0_eq : (box36647_0_gram121_left.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561949154)) = box36647_0_gram122_run0 := by decide +kernel

private theorem box36647_0_gram122_run : box36647_0_gram121_left.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561949154) = box36647_0_gram122_run0 :=
  box36647_0_gram122_run0_eq

def box36647_0_gram122 : Tree 11 := .close 7 0x6542425142a621a6a46561949154
private theorem box36647_0_gram122_checked : box36647_0_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram121_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram122_run (by decide +kernel)

private def box36647_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram121_right.bind (run row36647Orientation.signs 8 0x5462429692a1a9614251216561949154615221a6619495649154))).map Grid.toRows)
private def box36647_0_gram123_run0 : Option (Grid 11) := box36647_0_gram123_run0Rows.map Grid.ofRows
private theorem box36647_0_gram123_run0_eq : (box36647_0_gram121_right.bind (run row36647Orientation.signs 8 0x5462429692a1a9614251216561949154615221a6619495649154)) = box36647_0_gram123_run0 := by decide +kernel

private def box36647_0_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram123_run0.bind (run row36647Orientation.signs 5 0x5462429692a1a9614251))).map Grid.toRows)
private def box36647_0_gram123_run8 : Option (Grid 11) := box36647_0_gram123_run8Rows.map Grid.ofRows
private theorem box36647_0_gram123_run8_eq : (box36647_0_gram123_run0.bind (run row36647Orientation.signs 5 0x5462429692a1a9614251)) = box36647_0_gram123_run8 := by decide +kernel

private theorem box36647_0_gram123_run : box36647_0_gram121_right.bind (run row36647Orientation.signs 13 0x5462429692a1a9614251216561949154615221a6619495649154) = box36647_0_gram123_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5462429692a1a9614251216561949154615221a6619495649154 box36647_0_gram123_run0_eq (box36647_0_gram123_run8_eq)

def box36647_0_gram123 : Tree 11 := .close 13 0x5462429692a1a9614251216561949154615221a6619495649154
private theorem box36647_0_gram123_checked : box36647_0_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram123_run (by decide +kernel)

def box36647_0_gram121 : Tree 11 := .split 2 0xa9649564 4 5 (25564640403812) box36647_0_gram122 box36647_0_gram123
private theorem box36647_0_gram121_checked : box36647_0_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram113_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram121_run box36647_0_gram121_left_eq box36647_0_gram121_right_eq box36647_0_gram122_checked box36647_0_gram123_checked

def box36647_0_gram113 : Tree 11 := .split 0 0x0 4 6 (-168634836135958) box36647_0_gram114 box36647_0_gram121
private theorem box36647_0_gram113_checked : box36647_0_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram105_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram113_run box36647_0_gram113_left_eq box36647_0_gram113_right_eq box36647_0_gram114_checked box36647_0_gram121_checked

def box36647_0_gram105 : Tree 11 := .split 3 0x21a5a2656152 4 5 (12558258973617) box36647_0_gram106 box36647_0_gram113
theorem box36647_0_gram105_checked : box36647_0_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram104_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram105_run box36647_0_gram105_left_eq box36647_0_gram105_right_eq box36647_0_gram106_checked box36647_0_gram113_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
