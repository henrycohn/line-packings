module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27641_0_start : Option (Grid 12) := box27641_0_startRows.map Grid.ofRows
private theorem box27641_0_start_eq : (some (angleStart row27641Pattern row27641Cuts (203787883138514, 204157319045446))) = box27641_0_start := by decide +kernel

private def box27641_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_0_gram0_run0 : Option (Grid 12) := box27641_0_gram0_run0Rows.map Grid.ofRows
private theorem box27641_0_gram0_run0_eq : (box27641_0_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_0_gram0_run0 := by decide +kernel

private theorem box27641_0_gram0_run : box27641_0_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_0_gram0_run0 :=
  box27641_0_gram0_run0_eq

private def box27641_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram0_run0 0 0 5 9 (-102896873195222) false).map Grid.toRows)
private def box27641_0_gram0_left : Option (Grid 12) := box27641_0_gram0_leftRows.map Grid.ofRows
private theorem box27641_0_gram0_left_eq : splitChild? row27641Orientation.signs box27641_0_gram0_run0 0 0 5 9 (-102896873195222) false = box27641_0_gram0_left := by decide +kernel

private def box27641_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram0_run0 0 0 5 9 (-102896873195222) true).map Grid.toRows)
private def box27641_0_gram0_right : Option (Grid 12) := box27641_0_gram0_rightRows.map Grid.ofRows
private theorem box27641_0_gram0_right_eq : splitChild? row27641Orientation.signs box27641_0_gram0_run0 0 0 5 9 (-102896873195222) true = box27641_0_gram0_right := by decide +kernel

private def box27641_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram0_left.bind (run row27641Orientation.signs 14 0xa19595ba97a8ba53a841a34175a9a9b5ba95a3954395a19554939153))).map Grid.toRows)
private def box27641_0_gram1_run0 : Option (Grid 12) := box27641_0_gram1_run0Rows.map Grid.ofRows
private theorem box27641_0_gram1_run0_eq : (box27641_0_gram0_left.bind (run row27641Orientation.signs 14 0xa19595ba97a8ba53a841a34175a9a9b5ba95a3954395a19554939153)) = box27641_0_gram1_run0 := by decide +kernel

private theorem box27641_0_gram1_run : box27641_0_gram0_left.bind (run row27641Orientation.signs 14 0xa19595ba97a8ba53a841a34175a9a9b5ba95a3954395a19554939153) = box27641_0_gram1_run0 :=
  box27641_0_gram1_run0_eq

private def box27641_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram1_run0 0 0 1 9 (95571231008005) false).map Grid.toRows)
private def box27641_0_gram1_left : Option (Grid 12) := box27641_0_gram1_leftRows.map Grid.ofRows
private theorem box27641_0_gram1_left_eq : splitChild? row27641Orientation.signs box27641_0_gram1_run0 0 0 1 9 (95571231008005) false = box27641_0_gram1_left := by decide +kernel

private def box27641_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram1_run0 0 0 1 9 (95571231008005) true).map Grid.toRows)
private def box27641_0_gram1_right : Option (Grid 12) := box27641_0_gram1_rightRows.map Grid.ofRows
private theorem box27641_0_gram1_right_eq : splitChild? row27641Orientation.signs box27641_0_gram1_run0 0 0 1 9 (95571231008005) true = box27641_0_gram1_right := by decide +kernel

private def box27641_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram1_left.bind (run row27641Orientation.signs 18 0x95ba86b9b8a997a8a8977183ba5397a8a3987398a841a341a897a1948193a05196415041))).map Grid.toRows)
private def box27641_0_gram2_run0 : Option (Grid 12) := box27641_0_gram2_run0Rows.map Grid.ofRows
private theorem box27641_0_gram2_run0_eq : (box27641_0_gram1_left.bind (run row27641Orientation.signs 18 0x95ba86b9b8a997a8a8977183ba5397a8a3987398a841a341a897a1948193a05196415041)) = box27641_0_gram2_run0 := by decide +kernel

private theorem box27641_0_gram2_run : box27641_0_gram1_left.bind (run row27641Orientation.signs 18 0x95ba86b9b8a997a8a8977183ba5397a8a3987398a841a341a897a1948193a05196415041) = box27641_0_gram2_run0 :=
  box27641_0_gram2_run0_eq

private def box27641_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram2_run0 0 0 1 9 (70005857480957) false).map Grid.toRows)
private def box27641_0_gram2_left : Option (Grid 12) := box27641_0_gram2_leftRows.map Grid.ofRows
private theorem box27641_0_gram2_left_eq : splitChild? row27641Orientation.signs box27641_0_gram2_run0 0 0 1 9 (70005857480957) false = box27641_0_gram2_left := by decide +kernel

private def box27641_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram2_run0 0 0 1 9 (70005857480957) true).map Grid.toRows)
private def box27641_0_gram2_right : Option (Grid 12) := box27641_0_gram2_rightRows.map Grid.ofRows
private theorem box27641_0_gram2_right_eq : splitChild? row27641Orientation.signs box27641_0_gram2_run0 0 0 1 9 (70005857480957) true = box27641_0_gram2_right := by decide +kernel

private def box27641_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram2_left.bind (run row27641Orientation.signs 15 0x7062768186417190612070a9a0878194609486918491a091809196419041))).map Grid.toRows)
private def box27641_0_gram3_run0 : Option (Grid 12) := box27641_0_gram3_run0Rows.map Grid.ofRows
private theorem box27641_0_gram3_run0_eq : (box27641_0_gram2_left.bind (run row27641Orientation.signs 15 0x7062768186417190612070a9a0878194609486918491a091809196419041)) = box27641_0_gram3_run0 := by decide +kernel

private theorem box27641_0_gram3_run : box27641_0_gram2_left.bind (run row27641Orientation.signs 15 0x7062768186417190612070a9a0878194609486918491a091809196419041) = box27641_0_gram3_run0 :=
  box27641_0_gram3_run0_eq

def box27641_0_gram3 : Tree 12 := .close 15 0x7062768186417190612070a9a0878194609486918491a091809196419041
private theorem box27641_0_gram3_checked : box27641_0_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_0_gram3_run (by decide +kernel)

private def box27641_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram2_right.bind (run row27641Orientation.signs 19 0x70627691978171a970a997a8a987a08760948091a841719070a9a195a0958193a09150919031))).map Grid.toRows)
private def box27641_0_gram4_run0 : Option (Grid 12) := box27641_0_gram4_run0Rows.map Grid.ofRows
private theorem box27641_0_gram4_run0_eq : (box27641_0_gram2_right.bind (run row27641Orientation.signs 19 0x70627691978171a970a997a8a987a08760948091a841719070a9a195a0958193a09150919031)) = box27641_0_gram4_run0 := by decide +kernel

private theorem box27641_0_gram4_run : box27641_0_gram2_right.bind (run row27641Orientation.signs 19 0x70627691978171a970a997a8a987a08760948091a841719070a9a195a0958193a09150919031) = box27641_0_gram4_run0 :=
  box27641_0_gram4_run0_eq

def box27641_0_gram4 : Tree 12 := .close 19 0x70627691978171a970a997a8a987a08760948091a841719070a9a195a0958193a09150919031
private theorem box27641_0_gram4_checked : box27641_0_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_0_gram4_run (by decide +kernel)

def box27641_0_gram2 : Tree 12 := .split 18 0x95ba86b9b8a997a8a8977183ba5397a8a3987398a841a341a897a1948193a05196415041 1 9 (70005857480957) box27641_0_gram3 box27641_0_gram4
private theorem box27641_0_gram2_checked : box27641_0_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_0_gram2_run box27641_0_gram2_left_eq box27641_0_gram2_right_eq box27641_0_gram3_checked box27641_0_gram4_checked

private def box27641_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram1_right.bind (run row27641Orientation.signs 32 0x90646072706276819671762086b9b8a997a871a8a897609490a37193ba53607276919671a34171a970a997a8a3987398a897a9877193a051a841864197a87398a89771a5a19581935091a841))).map Grid.toRows)
private def box27641_0_gram5_run0 : Option (Grid 12) := box27641_0_gram5_run0Rows.map Grid.ofRows
private theorem box27641_0_gram5_run0_eq : (box27641_0_gram1_right.bind (run row27641Orientation.signs 32 0x90646072706276819671762086b9b8a997a871a8a897609490a37193ba53607276919671a34171a970a997a8a3987398a897a9877193a051a841864197a87398a89771a5a19581935091a841)) = box27641_0_gram5_run0 := by decide +kernel

private def box27641_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram5_run0.bind (run row27641Orientation.signs 6 0x906460727062768196717620))).map Grid.toRows)
private def box27641_0_gram5_run32 : Option (Grid 12) := box27641_0_gram5_run32Rows.map Grid.ofRows
private theorem box27641_0_gram5_run32_eq : (box27641_0_gram5_run0.bind (run row27641Orientation.signs 6 0x906460727062768196717620)) = box27641_0_gram5_run32 := by decide +kernel

private theorem box27641_0_gram5_run : box27641_0_gram1_right.bind (run row27641Orientation.signs 38 0x90646072706276819671762086b9b8a997a871a8a897609490a37193ba53607276919671a34171a970a997a8a3987398a897a9877193a051a841864197a87398a89771a5a19581935091a841) = box27641_0_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 6 0x90646072706276819671762086b9b8a997a871a8a897609490a37193ba53607276919671a34171a970a997a8a3987398a897a9877193a051a841864197a87398a89771a5a19581935091a841 box27641_0_gram5_run0_eq (box27641_0_gram5_run32_eq)

def box27641_0_gram5 : Tree 12 := .close 38 0x90646072706276819671762086b9b8a997a871a8a897609490a37193ba53607276919671a34171a970a997a8a3987398a897a9877193a051a841864197a87398a89771a5a19581935091a841
private theorem box27641_0_gram5_checked : box27641_0_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_0_gram5_run (by decide +kernel)

def box27641_0_gram1 : Tree 12 := .split 14 0xa19595ba97a8ba53a841a34175a9a9b5ba95a3954395a19554939153 1 9 (95571231008005) box27641_0_gram2 box27641_0_gram5
private theorem box27641_0_gram1_checked : box27641_0_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_0_gram1_run box27641_0_gram1_left_eq box27641_0_gram1_right_eq box27641_0_gram2_checked box27641_0_gram5_checked

private theorem box27641_0_gram6_run : box27641_0_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_0_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_0_gram0_right

private def box27641_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram0_right 0 0 1 9 (124298901499677) false).map Grid.toRows)
private def box27641_0_gram6_left : Option (Grid 12) := box27641_0_gram6_leftRows.map Grid.ofRows
private theorem box27641_0_gram6_left_eq : splitChild? row27641Orientation.signs box27641_0_gram0_right 0 0 1 9 (124298901499677) false = box27641_0_gram6_left := by decide +kernel

private def box27641_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram0_right 0 0 1 9 (124298901499677) true).map Grid.toRows)
private def box27641_0_gram6_right : Option (Grid 12) := box27641_0_gram6_rightRows.map Grid.ofRows
private theorem box27641_0_gram6_right_eq : splitChild? row27641Orientation.signs box27641_0_gram0_right 0 0 1 9 (124298901499677) true = box27641_0_gram6_right := by decide +kernel

private def box27641_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram6_left.bind (run row27641Orientation.signs 3 0x97a8a89797a8))).map Grid.toRows)
private def box27641_0_gram7_run0 : Option (Grid 12) := box27641_0_gram7_run0Rows.map Grid.ofRows
private theorem box27641_0_gram7_run0_eq : (box27641_0_gram6_left.bind (run row27641Orientation.signs 3 0x97a8a89797a8)) = box27641_0_gram7_run0 := by decide +kernel

private theorem box27641_0_gram7_run : box27641_0_gram6_left.bind (run row27641Orientation.signs 3 0x97a8a89797a8) = box27641_0_gram7_run0 :=
  box27641_0_gram7_run0_eq

private def box27641_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram7_run0 0 0 5 9 (-58253375634566) false).map Grid.toRows)
private def box27641_0_gram7_left : Option (Grid 12) := box27641_0_gram7_leftRows.map Grid.ofRows
private theorem box27641_0_gram7_left_eq : splitChild? row27641Orientation.signs box27641_0_gram7_run0 0 0 5 9 (-58253375634566) false = box27641_0_gram7_left := by decide +kernel

private def box27641_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram7_run0 0 0 5 9 (-58253375634566) true).map Grid.toRows)
private def box27641_0_gram7_right : Option (Grid 12) := box27641_0_gram7_rightRows.map Grid.ofRows
private theorem box27641_0_gram7_right_eq : splitChild? row27641Orientation.signs box27641_0_gram7_run0 0 0 5 9 (-58253375634566) true = box27641_0_gram7_right := by decide +kernel

private theorem box27641_0_gram8_run : box27641_0_gram7_left.bind (run row27641Orientation.signs 0 0x0) = box27641_0_gram7_left :=
  run_from_zero row27641Orientation.signs 0 box27641_0_gram7_left

private def box27641_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram7_left 0 0 1 9 (84369692726793) false).map Grid.toRows)
private def box27641_0_gram8_left : Option (Grid 12) := box27641_0_gram8_leftRows.map Grid.ofRows
private theorem box27641_0_gram8_left_eq : splitChild? row27641Orientation.signs box27641_0_gram7_left 0 0 1 9 (84369692726793) false = box27641_0_gram8_left := by decide +kernel

private def box27641_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram7_left 0 0 1 9 (84369692726793) true).map Grid.toRows)
private def box27641_0_gram8_right : Option (Grid 12) := box27641_0_gram8_rightRows.map Grid.ofRows
private theorem box27641_0_gram8_right_eq : splitChild? row27641Orientation.signs box27641_0_gram7_left 0 0 1 9 (84369692726793) true = box27641_0_gram8_right := by decide +kernel

private def box27641_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram8_left.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391a8419641612097a860948193718396416120a8976094964190314031612086b997a873986094918484914391a051a841964190314031a1949184849381934391))).map Grid.toRows)
private def box27641_0_gram9_run0 : Option (Grid 12) := box27641_0_gram9_run0Rows.map Grid.ofRows
private theorem box27641_0_gram9_run0_eq : (box27641_0_gram8_left.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391a8419641612097a860948193718396416120a8976094964190314031612086b997a873986094918484914391a051a841964190314031a1949184849381934391)) = box27641_0_gram9_run0 := by decide +kernel

private def box27641_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram9_run0.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391))).map Grid.toRows)
private def box27641_0_gram9_run32 : Option (Grid 12) := box27641_0_gram9_run32Rows.map Grid.ofRows
private theorem box27641_0_gram9_run32_eq : (box27641_0_gram9_run0.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391)) = box27641_0_gram9_run32 := by decide +kernel

private def box27641_0_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram9_run32.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a087639460949184))).map Grid.toRows)
private def box27641_0_gram9_run64 : Option (Grid 12) := box27641_0_gram9_run64Rows.map Grid.ofRows
private theorem box27641_0_gram9_run64_eq : (box27641_0_gram9_run32.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a087639460949184)) = box27641_0_gram9_run64 := by decide +kernel

private def box27641_0_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram9_run64.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a1907190))).map Grid.toRows)
private def box27641_0_gram9_run96 : Option (Grid 12) := box27641_0_gram9_run96Rows.map Grid.ofRows
private theorem box27641_0_gram9_run96_eq : (box27641_0_gram9_run64.bind (run row27641Orientation.signs 32 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a1907190)) = box27641_0_gram9_run96 := by decide +kernel

private def box27641_0_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram9_run96.bind (run row27641Orientation.signs 20 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160))).map Grid.toRows)
private def box27641_0_gram9_run128 : Option (Grid 12) := box27641_0_gram9_run128Rows.map Grid.ofRows
private theorem box27641_0_gram9_run128_eq : (box27641_0_gram9_run96.bind (run row27641Orientation.signs 20 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160)) = box27641_0_gram9_run128 := by decide +kernel

private theorem box27641_0_gram9_run : box27641_0_gram8_left.bind (run row27641Orientation.signs 148 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391a8419641612097a860948193718396416120a8976094964190314031612086b997a873986094918484914391a051a841964190314031a1949184849381934391) = box27641_0_gram9_run128 :=
  run_from_eq row27641Orientation.signs 32 116 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391a8419641612097a860948193718396416120a8976094964190314031612086b997a873986094918484914391a051a841964190314031a1949184849381934391 box27641_0_gram9_run0_eq (run_from_eq row27641Orientation.signs 32 84 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391 box27641_0_gram9_run32_eq (run_from_eq row27641Orientation.signs 32 52 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a087639460949184 box27641_0_gram9_run64_eq (run_from_eq row27641Orientation.signs 32 20 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a1907190 box27641_0_gram9_run96_eq (box27641_0_gram9_run128_eq))))

def box27641_0_gram9 : Tree 12 := .close 148 0x763276818671736132a07620321071a997a8a287a08771a57563706276918261a841a341a1902160762086a7a09771a565b375637062a691869176919651a8416021a19021607620612070a997a8a897a09771a560948193756371637062a84190316021a190719021607620612075a970a997a8a3987398a897a09763946094918465b3819370628491a0919651a8419031403160212160612070a997a8a897a08763946094918465b38193706284914391a09180919651a84196418041903160212160612097a8a89763946094918465b384919641403160212160612097a8a897639460944391a8419641612097a860948193718396416120a8976094964190314031612086b997a873986094918484914391a051a841964190314031a1949184849381934391
private theorem box27641_0_gram9_checked : box27641_0_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27641_0_gram9_run (by decide +kernel)

private def box27641_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram8_right.bind (run row27641Orientation.signs 32 0x75a997a87398a897a193a841a34197a8a398a897a193a841a34197a8a398a193a841a341a193a341a398a897a1937183a051a84197a8a3987398a897a19397a8a398a841a3414031a195819343919031))).map Grid.toRows)
private def box27641_0_gram10_run0 : Option (Grid 12) := box27641_0_gram10_run0Rows.map Grid.ofRows
private theorem box27641_0_gram10_run0_eq : (box27641_0_gram8_right.bind (run row27641Orientation.signs 32 0x75a997a87398a897a193a841a34197a8a398a897a193a841a34197a8a398a193a841a341a193a341a398a897a1937183a051a84197a8a3987398a897a19397a8a398a841a3414031a195819343919031)) = box27641_0_gram10_run0 := by decide +kernel

private def box27641_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram10_run0.bind (run row27641Orientation.signs 8 0x75a997a87398a897a193a841a34197a8))).map Grid.toRows)
private def box27641_0_gram10_run32 : Option (Grid 12) := box27641_0_gram10_run32Rows.map Grid.ofRows
private theorem box27641_0_gram10_run32_eq : (box27641_0_gram10_run0.bind (run row27641Orientation.signs 8 0x75a997a87398a897a193a841a34197a8)) = box27641_0_gram10_run32 := by decide +kernel

private theorem box27641_0_gram10_run : box27641_0_gram8_right.bind (run row27641Orientation.signs 40 0x75a997a87398a897a193a841a34197a8a398a897a193a841a34197a8a398a193a841a341a193a341a398a897a1937183a051a84197a8a3987398a897a19397a8a398a841a3414031a195819343919031) = box27641_0_gram10_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0x75a997a87398a897a193a841a34197a8a398a897a193a841a34197a8a398a193a841a341a193a341a398a897a1937183a051a84197a8a3987398a897a19397a8a398a841a3414031a195819343919031 box27641_0_gram10_run0_eq (box27641_0_gram10_run32_eq)

private def box27641_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram10_run32 0 0 5 9 (-80575124414894) false).map Grid.toRows)
private def box27641_0_gram10_left : Option (Grid 12) := box27641_0_gram10_leftRows.map Grid.ofRows
private theorem box27641_0_gram10_left_eq : splitChild? row27641Orientation.signs box27641_0_gram10_run32 0 0 5 9 (-80575124414894) false = box27641_0_gram10_left := by decide +kernel

private def box27641_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram10_run32 0 0 5 9 (-80575124414894) true).map Grid.toRows)
private def box27641_0_gram10_right : Option (Grid 12) := box27641_0_gram10_rightRows.map Grid.ofRows
private theorem box27641_0_gram10_right_eq : splitChild? row27641Orientation.signs box27641_0_gram10_run32 0 0 5 9 (-80575124414894) true = box27641_0_gram10_right := by decide +kernel

private def box27641_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram10_left.bind (run row27641Orientation.signs 32 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398a987a18771a57193a0919781a84175a97398a897a18771a571939781a051a84175a997a87398a897a18771a57193a84175a997a875987398a897a1958593a841))).map Grid.toRows)
private def box27641_0_gram11_run0 : Option (Grid 12) := box27641_0_gram11_run0Rows.map Grid.ofRows
private theorem box27641_0_gram11_run0_eq : (box27641_0_gram10_left.bind (run row27641Orientation.signs 32 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398a987a18771a57193a0919781a84175a97398a897a18771a571939781a051a84175a997a87398a897a18771a57193a84175a997a875987398a897a1958593a841)) = box27641_0_gram11_run0 := by decide +kernel

private def box27641_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram11_run0.bind (run row27641Orientation.signs 23 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398))).map Grid.toRows)
private def box27641_0_gram11_run32 : Option (Grid 12) := box27641_0_gram11_run32Rows.map Grid.ofRows
private theorem box27641_0_gram11_run32_eq : (box27641_0_gram11_run0.bind (run row27641Orientation.signs 23 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398)) = box27641_0_gram11_run32 := by decide +kernel

private theorem box27641_0_gram11_run : box27641_0_gram10_left.bind (run row27641Orientation.signs 55 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398a987a18771a57193a0919781a84175a97398a897a18771a571939781a051a84175a997a87398a897a18771a57193a84175a997a875987398a897a1958593a841) = box27641_0_gram11_run32 :=
  run_from_eq row27641Orientation.signs 32 23 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398a987a18771a57193a0919781a84175a97398a897a18771a571939781a051a84175a997a87398a897a18771a57193a84175a997a875987398a897a1958593a841 box27641_0_gram11_run0_eq (box27641_0_gram11_run32_eq)

def box27641_0_gram11 : Tree 12 := .close 55 0x9460964096106094607276919781967171a970a997a8a897a097a987a18771a57193a0919781a84175a970a97398a987a18771a57193a0919781a84175a97398a897a18771a571939781a051a84175a997a87398a897a18771a57193a84175a997a875987398a897a1958593a841
private theorem box27641_0_gram11_checked : box27641_0_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27641_0_gram11_run (by decide +kernel)

private def box27641_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram10_right.bind (run row27641Orientation.signs 16 0x9064607276919781967170a971a5a091978175a97598a18771a5859375937193))).map Grid.toRows)
private def box27641_0_gram12_run0 : Option (Grid 12) := box27641_0_gram12_run0Rows.map Grid.ofRows
private theorem box27641_0_gram12_run0_eq : (box27641_0_gram10_right.bind (run row27641Orientation.signs 16 0x9064607276919781967170a971a5a091978175a97598a18771a5859375937193)) = box27641_0_gram12_run0 := by decide +kernel

private theorem box27641_0_gram12_run : box27641_0_gram10_right.bind (run row27641Orientation.signs 16 0x9064607276919781967170a971a5a091978175a97598a18771a5859375937193) = box27641_0_gram12_run0 :=
  box27641_0_gram12_run0_eq

def box27641_0_gram12 : Tree 12 := .close 16 0x9064607276919781967170a971a5a091978175a97598a18771a5859375937193
private theorem box27641_0_gram12_checked : box27641_0_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27641_0_gram12_run (by decide +kernel)

def box27641_0_gram10 : Tree 12 := .split 40 0x75a997a87398a897a193a841a34197a8a398a897a193a841a34197a8a398a193a841a341a193a341a398a897a1937183a051a84197a8a3987398a897a19397a8a398a841a3414031a195819343919031 5 9 (-80575124414894) box27641_0_gram11 box27641_0_gram12
private theorem box27641_0_gram10_checked : box27641_0_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_0_gram10_run box27641_0_gram10_left_eq box27641_0_gram10_right_eq box27641_0_gram11_checked box27641_0_gram12_checked

def box27641_0_gram8 : Tree 12 := .split 0 0x0 1 9 (84369692726793) box27641_0_gram9 box27641_0_gram10
private theorem box27641_0_gram8_checked : box27641_0_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_0_gram8_run box27641_0_gram8_left_eq box27641_0_gram8_right_eq box27641_0_gram9_checked box27641_0_gram10_checked

private def box27641_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram7_right.bind (run row27641Orientation.signs 10 0x975375a997a87398a89797a5a89585a975988593))).map Grid.toRows)
private def box27641_0_gram13_run0 : Option (Grid 12) := box27641_0_gram13_run0Rows.map Grid.ofRows
private theorem box27641_0_gram13_run0_eq : (box27641_0_gram7_right.bind (run row27641Orientation.signs 10 0x975375a997a87398a89797a5a89585a975988593)) = box27641_0_gram13_run0 := by decide +kernel

private theorem box27641_0_gram13_run : box27641_0_gram7_right.bind (run row27641Orientation.signs 10 0x975375a997a87398a89797a5a89585a975988593) = box27641_0_gram13_run0 :=
  box27641_0_gram13_run0_eq

def box27641_0_gram13 : Tree 12 := .close 10 0x975375a997a87398a89797a5a89585a975988593
private theorem box27641_0_gram13_checked : box27641_0_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27641_0_gram13_run (by decide +kernel)

def box27641_0_gram7 : Tree 12 := .split 3 0x97a8a89797a8 5 9 (-58253375634566) box27641_0_gram8 box27641_0_gram13
private theorem box27641_0_gram7_checked : box27641_0_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_0_gram7_run box27641_0_gram7_left_eq box27641_0_gram7_right_eq box27641_0_gram8_checked box27641_0_gram13_checked

private def box27641_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram6_right.bind (run row27641Orientation.signs 3 0x97a8a89797a8))).map Grid.toRows)
private def box27641_0_gram14_run0 : Option (Grid 12) := box27641_0_gram14_run0Rows.map Grid.ofRows
private theorem box27641_0_gram14_run0_eq : (box27641_0_gram6_right.bind (run row27641Orientation.signs 3 0x97a8a89797a8)) = box27641_0_gram14_run0 := by decide +kernel

private theorem box27641_0_gram14_run : box27641_0_gram6_right.bind (run row27641Orientation.signs 3 0x97a8a89797a8) = box27641_0_gram14_run0 :=
  box27641_0_gram14_run0_eq

private def box27641_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram14_run0 0 0 5 9 (-58253375634566) false).map Grid.toRows)
private def box27641_0_gram14_left : Option (Grid 12) := box27641_0_gram14_leftRows.map Grid.ofRows
private theorem box27641_0_gram14_left_eq : splitChild? row27641Orientation.signs box27641_0_gram14_run0 0 0 5 9 (-58253375634566) false = box27641_0_gram14_left := by decide +kernel

private def box27641_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram14_run0 0 0 5 9 (-58253375634566) true).map Grid.toRows)
private def box27641_0_gram14_right : Option (Grid 12) := box27641_0_gram14_rightRows.map Grid.ofRows
private theorem box27641_0_gram14_right_eq : splitChild? row27641Orientation.signs box27641_0_gram14_run0 0 0 5 9 (-58253375634566) true = box27641_0_gram14_right := by decide +kernel

private def box27641_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram14_left.bind (run row27641Orientation.signs 17 0x97a87398a84171a5a184a193a398a897a34197a8439150914381a841a19581939153))).map Grid.toRows)
private def box27641_0_gram15_run0 : Option (Grid 12) := box27641_0_gram15_run0Rows.map Grid.ofRows
private theorem box27641_0_gram15_run0_eq : (box27641_0_gram14_left.bind (run row27641Orientation.signs 17 0x97a87398a84171a5a184a193a398a897a34197a8439150914381a841a19581939153)) = box27641_0_gram15_run0 := by decide +kernel

private theorem box27641_0_gram15_run : box27641_0_gram14_left.bind (run row27641Orientation.signs 17 0x97a87398a84171a5a184a193a398a897a34197a8439150914381a841a19581939153) = box27641_0_gram15_run0 :=
  box27641_0_gram15_run0_eq

private def box27641_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram15_run0 0 0 1 9 (153645132423752) false).map Grid.toRows)
private def box27641_0_gram15_left : Option (Grid 12) := box27641_0_gram15_leftRows.map Grid.ofRows
private theorem box27641_0_gram15_left_eq : splitChild? row27641Orientation.signs box27641_0_gram15_run0 0 0 1 9 (153645132423752) false = box27641_0_gram15_left := by decide +kernel

private def box27641_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_0_gram15_run0 0 0 1 9 (153645132423752) true).map Grid.toRows)
private def box27641_0_gram15_right : Option (Grid 12) := box27641_0_gram15_rightRows.map Grid.ofRows
private theorem box27641_0_gram15_right_eq : splitChild? row27641Orientation.signs box27641_0_gram15_run0 0 0 1 9 (153645132423752) true = box27641_0_gram15_right := by decide +kernel

private def box27641_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram15_left.bind (run row27641Orientation.signs 22 0x71a881a7a18771a575a371939781a841a341719075a970a997a8a3987398a897a184819371934391a0519031))).map Grid.toRows)
private def box27641_0_gram16_run0 : Option (Grid 12) := box27641_0_gram16_run0Rows.map Grid.ofRows
private theorem box27641_0_gram16_run0_eq : (box27641_0_gram15_left.bind (run row27641Orientation.signs 22 0x71a881a7a18771a575a371939781a841a341719075a970a997a8a3987398a897a184819371934391a0519031)) = box27641_0_gram16_run0 := by decide +kernel

private theorem box27641_0_gram16_run : box27641_0_gram15_left.bind (run row27641Orientation.signs 22 0x71a881a7a18771a575a371939781a841a341719075a970a997a8a3987398a897a184819371934391a0519031) = box27641_0_gram16_run0 :=
  box27641_0_gram16_run0_eq

def box27641_0_gram16 : Tree 12 := .close 22 0x71a881a7a18771a575a371939781a841a341719075a970a997a8a3987398a897a184819371934391a0519031
private theorem box27641_0_gram16_checked : box27641_0_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_0_gram16_run (by decide +kernel)

private def box27641_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram15_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_0_gram17_run0 : Option (Grid 12) := box27641_0_gram17_run0Rows.map Grid.ofRows
private theorem box27641_0_gram17_run0_eq : (box27641_0_gram15_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_0_gram17_run0 := by decide +kernel

private theorem box27641_0_gram17_run : box27641_0_gram15_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_0_gram17_run0 :=
  box27641_0_gram17_run0_eq

def box27641_0_gram17 : Tree 12 := .close 1 0x9051
private theorem box27641_0_gram17_checked : box27641_0_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_0_gram17_run (by decide +kernel)

def box27641_0_gram15 : Tree 12 := .split 17 0x97a87398a84171a5a184a193a398a897a34197a8439150914381a841a19581939153 1 9 (153645132423752) box27641_0_gram16 box27641_0_gram17
private theorem box27641_0_gram15_checked : box27641_0_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_0_gram15_run box27641_0_gram15_left_eq box27641_0_gram15_right_eq box27641_0_gram16_checked box27641_0_gram17_checked

private def box27641_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_0_gram14_right.bind (run row27641Orientation.signs 10 0x975375a997a87398a89797a5a89585a975988593))).map Grid.toRows)
private def box27641_0_gram18_run0 : Option (Grid 12) := box27641_0_gram18_run0Rows.map Grid.ofRows
private theorem box27641_0_gram18_run0_eq : (box27641_0_gram14_right.bind (run row27641Orientation.signs 10 0x975375a997a87398a89797a5a89585a975988593)) = box27641_0_gram18_run0 := by decide +kernel

private theorem box27641_0_gram18_run : box27641_0_gram14_right.bind (run row27641Orientation.signs 10 0x975375a997a87398a89797a5a89585a975988593) = box27641_0_gram18_run0 :=
  box27641_0_gram18_run0_eq

def box27641_0_gram18 : Tree 12 := .close 10 0x975375a997a87398a89797a5a89585a975988593
private theorem box27641_0_gram18_checked : box27641_0_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_0_gram18_run (by decide +kernel)

def box27641_0_gram14 : Tree 12 := .split 3 0x97a8a89797a8 5 9 (-58253375634566) box27641_0_gram15 box27641_0_gram18
private theorem box27641_0_gram14_checked : box27641_0_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_0_gram14_run box27641_0_gram14_left_eq box27641_0_gram14_right_eq box27641_0_gram15_checked box27641_0_gram18_checked

def box27641_0_gram6 : Tree 12 := .split 0 0x0 1 9 (124298901499677) box27641_0_gram7 box27641_0_gram14
private theorem box27641_0_gram6_checked : box27641_0_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_0_gram6_run box27641_0_gram6_left_eq box27641_0_gram6_right_eq box27641_0_gram7_checked box27641_0_gram14_checked

def box27641_0_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-102896873195222) box27641_0_gram1 box27641_0_gram6
private theorem box27641_0_gram0_checked : box27641_0_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_0_start = true :=
  Tree.checkToFrom_split_eq box27641_0_gram0_run box27641_0_gram0_left_eq box27641_0_gram0_right_eq box27641_0_gram1_checked box27641_0_gram6_checked

def box27641_0 : CoherenceTree 12 := .box box27641_0_gram0

theorem box27641_0_checked : box27641_0.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27641_0_gram0)
    box27641_0_start_eq box27641_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
