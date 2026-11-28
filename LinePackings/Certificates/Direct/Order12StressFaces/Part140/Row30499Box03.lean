module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30499_3_start : Option (Grid 12) := box30499_3_startRows.map Grid.ofRows
private theorem box30499_3_start_eq : (some (angleStart row30499Pattern row30499Cuts (206373934487043, 206743370393976))) = box30499_3_start := by decide +kernel

private def box30499_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_3_start.bind (run row30499Orientation.signs 12 0x607270a2a5b795b765b742a7b49770a6806386a2a082a062))).map Grid.toRows)
private def box30499_3_gram0_run0 : Option (Grid 12) := box30499_3_gram0_run0Rows.map Grid.ofRows
private theorem box30499_3_gram0_run0_eq : (box30499_3_start.bind (run row30499Orientation.signs 12 0x607270a2a5b795b765b742a7b49770a6806386a2a082a062)) = box30499_3_gram0_run0 := by decide +kernel

private theorem box30499_3_gram0_run : box30499_3_start.bind (run row30499Orientation.signs 12 0x607270a2a5b795b765b742a7b49770a6806386a2a082a062) = box30499_3_gram0_run0 :=
  box30499_3_gram0_run0_eq

private def box30499_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_3_gram0_run0 0 0 5 10 (81301792169639) false).map Grid.toRows)
private def box30499_3_gram0_left : Option (Grid 12) := box30499_3_gram0_leftRows.map Grid.ofRows
private theorem box30499_3_gram0_left_eq : splitChild? row30499Orientation.signs box30499_3_gram0_run0 0 0 5 10 (81301792169639) false = box30499_3_gram0_left := by decide +kernel

private def box30499_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_3_gram0_run0 0 0 5 10 (81301792169639) true).map Grid.toRows)
private def box30499_3_gram0_right : Option (Grid 12) := box30499_3_gram0_rightRows.map Grid.ofRows
private theorem box30499_3_gram0_right_eq : splitChild? row30499Orientation.signs box30499_3_gram0_run0 0 0 5 10 (81301792169639) true = box30499_3_gram0_right := by decide +kernel

private def box30499_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_3_gram0_left.bind (run row30499Orientation.signs 30 0xb75474a2b7915471425171b942a5b175917571b491a4a152b4715471a5415497a975b175a154756254a1712065a2a152215095b754b765a775a250a2))).map Grid.toRows)
private def box30499_3_gram1_run0 : Option (Grid 12) := box30499_3_gram1_run0Rows.map Grid.ofRows
private theorem box30499_3_gram1_run0_eq : (box30499_3_gram0_left.bind (run row30499Orientation.signs 30 0xb75474a2b7915471425171b942a5b175917571b491a4a152b4715471a5415497a975b175a154756254a1712065a2a152215095b754b765a775a250a2)) = box30499_3_gram1_run0 := by decide +kernel

private theorem box30499_3_gram1_run : box30499_3_gram0_left.bind (run row30499Orientation.signs 30 0xb75474a2b7915471425171b942a5b175917571b491a4a152b4715471a5415497a975b175a154756254a1712065a2a152215095b754b765a775a250a2) = box30499_3_gram1_run0 :=
  box30499_3_gram1_run0_eq

def box30499_3_gram1 : Tree 12 := .close 30 0xb75474a2b7915471425171b942a5b175917571b491a4a152b4715471a5415497a975b175a154756254a1712065a2a152215095b754b765a775a250a2
private theorem box30499_3_gram1_checked : box30499_3_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30499_3_gram1_run (by decide +kernel)

private def box30499_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_3_gram0_right.bind (run row30499Orientation.signs 4 0xb052b26565a250a2))).map Grid.toRows)
private def box30499_3_gram2_run0 : Option (Grid 12) := box30499_3_gram2_run0Rows.map Grid.ofRows
private theorem box30499_3_gram2_run0_eq : (box30499_3_gram0_right.bind (run row30499Orientation.signs 4 0xb052b26565a250a2)) = box30499_3_gram2_run0 := by decide +kernel

private theorem box30499_3_gram2_run : box30499_3_gram0_right.bind (run row30499Orientation.signs 4 0xb052b26565a250a2) = box30499_3_gram2_run0 :=
  box30499_3_gram2_run0_eq

private def box30499_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_3_gram2_run0 0 0 5 10 (111379387518069) false).map Grid.toRows)
private def box30499_3_gram2_left : Option (Grid 12) := box30499_3_gram2_leftRows.map Grid.ofRows
private theorem box30499_3_gram2_left_eq : splitChild? row30499Orientation.signs box30499_3_gram2_run0 0 0 5 10 (111379387518069) false = box30499_3_gram2_left := by decide +kernel

private def box30499_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_3_gram2_run0 0 0 5 10 (111379387518069) true).map Grid.toRows)
private def box30499_3_gram2_right : Option (Grid 12) := box30499_3_gram2_rightRows.map Grid.ofRows
private theorem box30499_3_gram2_right_eq : splitChild? row30499Orientation.signs box30499_3_gram2_run0 0 0 5 10 (111379387518069) true = box30499_3_gram2_right := by decide +kernel

private def box30499_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_3_gram2_left.bind (run row30499Orientation.signs 32 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120541050a840a6a0b484a24051504121506430421040ba50a85497ba754375806386a2b0a270a250a2a08275624051215095b7549782a5ba75b26575a265a250a2))).map Grid.toRows)
private def box30499_3_gram3_run0 : Option (Grid 12) := box30499_3_gram3_run0Rows.map Grid.ofRows
private theorem box30499_3_gram3_run0_eq : (box30499_3_gram2_left.bind (run row30499Orientation.signs 32 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120541050a840a6a0b484a24051504121506430421040ba50a85497ba754375806386a2b0a270a250a2a08275624051215095b7549782a5ba75b26575a265a250a2)) = box30499_3_gram3_run0 := by decide +kernel

private def box30499_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_3_gram3_run0.bind (run row30499Orientation.signs 18 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120))).map Grid.toRows)
private def box30499_3_gram3_run32 : Option (Grid 12) := box30499_3_gram3_run32Rows.map Grid.ofRows
private theorem box30499_3_gram3_run32_eq : (box30499_3_gram3_run0.bind (run row30499Orientation.signs 18 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120)) = box30499_3_gram3_run32 := by decide +kernel

private theorem box30499_3_gram3_run : box30499_3_gram2_left.bind (run row30499Orientation.signs 50 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120541050a840a6a0b484a24051504121506430421040ba50a85497ba754375806386a2b0a270a250a2a08275624051215095b7549782a5ba75b26575a265a250a2) = box30499_3_gram3_run32 :=
  run_from_eq row30499Orientation.signs 32 18 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120541050a840a6a0b484a24051504121506430421040ba50a85497ba754375806386a2b0a270a250a2a08275624051215095b7549782a5ba75b26575a265a250a2 box30499_3_gram3_run0_eq (box30499_3_gram3_run32_eq)

def box30499_3_gram3 : Tree 12 := .close 50 0x4085508484a254a250a240a2a042405142a0428050a842a5a05454714051504184a07120541050a840a6a0b484a24051504121506430421040ba50a85497ba754375806386a2b0a270a250a2a08275624051215095b7549782a5ba75b26575a265a250a2
private theorem box30499_3_gram3_checked : box30499_3_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30499_3_gram3_run (by decide +kernel)

private def box30499_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_3_gram2_right.bind (run row30499Orientation.signs 27 0x5042405142504230541040ba50a854b7a0b4b0a4ba627562b0524051504140ba50a865b754b7b7a5b2a5ba75b06565a2b0a250a2ba52))).map Grid.toRows)
private def box30499_3_gram4_run0 : Option (Grid 12) := box30499_3_gram4_run0Rows.map Grid.ofRows
private theorem box30499_3_gram4_run0_eq : (box30499_3_gram2_right.bind (run row30499Orientation.signs 27 0x5042405142504230541040ba50a854b7a0b4b0a4ba627562b0524051504140ba50a865b754b7b7a5b2a5ba75b06565a2b0a250a2ba52)) = box30499_3_gram4_run0 := by decide +kernel

private theorem box30499_3_gram4_run : box30499_3_gram2_right.bind (run row30499Orientation.signs 27 0x5042405142504230541040ba50a854b7a0b4b0a4ba627562b0524051504140ba50a865b754b7b7a5b2a5ba75b06565a2b0a250a2ba52) = box30499_3_gram4_run0 :=
  box30499_3_gram4_run0_eq

def box30499_3_gram4 : Tree 12 := .close 27 0x5042405142504230541040ba50a854b7a0b4b0a4ba627562b0524051504140ba50a865b754b7b7a5b2a5ba75b06565a2b0a250a2ba52
private theorem box30499_3_gram4_checked : box30499_3_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30499_3_gram4_run (by decide +kernel)

def box30499_3_gram2 : Tree 12 := .split 4 0xb052b26565a250a2 5 10 (111379387518069) box30499_3_gram3 box30499_3_gram4
private theorem box30499_3_gram2_checked : box30499_3_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_3_gram2_run box30499_3_gram2_left_eq box30499_3_gram2_right_eq box30499_3_gram3_checked box30499_3_gram4_checked

def box30499_3_gram0 : Tree 12 := .split 12 0x607270a2a5b795b765b742a7b49770a6806386a2a082a062 5 10 (81301792169639) box30499_3_gram1 box30499_3_gram2
private theorem box30499_3_gram0_checked : box30499_3_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_3_start = true :=
  Tree.checkToFrom_split_eq box30499_3_gram0_run box30499_3_gram0_left_eq box30499_3_gram0_right_eq box30499_3_gram1_checked box30499_3_gram2_checked

def box30499_3 : CoherenceTree 12 := .box box30499_3_gram0

theorem box30499_3_checked : box30499_3.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30499_3_gram0)
    box30499_3_start_eq box30499_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
