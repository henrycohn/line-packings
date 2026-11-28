module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram1645_run : box27686_19_gram1644_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1644_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1644_left

private def box27686_19_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1644_left 0 0 1 7 (-53813768720591) false).map Grid.toRows)
private def box27686_19_gram1645_left : Option (Grid 12) := box27686_19_gram1645_leftRows.map Grid.ofRows
private theorem box27686_19_gram1645_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1644_left 0 0 1 7 (-53813768720591) false = box27686_19_gram1645_left := by decide +kernel

private def box27686_19_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1644_left 0 0 1 7 (-53813768720591) true).map Grid.toRows)
private def box27686_19_gram1645_right : Option (Grid 12) := box27686_19_gram1645_rightRows.map Grid.ofRows
private theorem box27686_19_gram1645_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1644_left 0 0 1 7 (-53813768720591) true = box27686_19_gram1645_right := by decide +kernel

private def box27686_19_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1645_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_19_gram1646_run0 : Option (Grid 12) := box27686_19_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1646_run0_eq : (box27686_19_gram1645_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_19_gram1646_run0 := by decide +kernel

private theorem box27686_19_gram1646_run : box27686_19_gram1645_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_19_gram1646_run0 :=
  box27686_19_gram1646_run0_eq

def box27686_19_gram1646 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_19_gram1646_checked : box27686_19_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1645_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1646_run (by decide +kernel)

private def box27686_19_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1645_right.bind (run row27686Orientation.signs 4 0xa3877183817387a1))).map Grid.toRows)
private def box27686_19_gram1647_run0 : Option (Grid 12) := box27686_19_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1647_run0_eq : (box27686_19_gram1645_right.bind (run row27686Orientation.signs 4 0xa3877183817387a1)) = box27686_19_gram1647_run0 := by decide +kernel

private theorem box27686_19_gram1647_run : box27686_19_gram1645_right.bind (run row27686Orientation.signs 4 0xa3877183817387a1) = box27686_19_gram1647_run0 :=
  box27686_19_gram1647_run0_eq

private def box27686_19_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1647_run0 0 0 3 7 (135905824553942) false).map Grid.toRows)
private def box27686_19_gram1647_left : Option (Grid 12) := box27686_19_gram1647_leftRows.map Grid.ofRows
private theorem box27686_19_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1647_run0 0 0 3 7 (135905824553942) false = box27686_19_gram1647_left := by decide +kernel

private def box27686_19_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1647_run0 0 0 3 7 (135905824553942) true).map Grid.toRows)
private def box27686_19_gram1647_right : Option (Grid 12) := box27686_19_gram1647_rightRows.map Grid.ofRows
private theorem box27686_19_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1647_run0 0 0 3 7 (135905824553942) true = box27686_19_gram1647_right := by decide +kernel

private def box27686_19_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1647_left.bind (run row27686Orientation.signs 32 0xb18321733270b398b783983190317031918371837083847392738173807387a19830b3a8a387a2877183b083708382738173a0738073914387a1437187317031))).map Grid.toRows)
private def box27686_19_gram1648_run0 : Option (Grid 12) := box27686_19_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1648_run0_eq : (box27686_19_gram1647_left.bind (run row27686Orientation.signs 32 0xb18321733270b398b783983190317031918371837083847392738173807387a19830b3a8a387a2877183b083708382738173a0738073914387a1437187317031)) = box27686_19_gram1648_run0 := by decide +kernel

private theorem box27686_19_gram1648_run : box27686_19_gram1647_left.bind (run row27686Orientation.signs 32 0xb18321733270b398b783983190317031918371837083847392738173807387a19830b3a8a387a2877183b083708382738173a0738073914387a1437187317031) = box27686_19_gram1648_run0 :=
  box27686_19_gram1648_run0_eq

private def box27686_19_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1648_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram1648_left : Option (Grid 12) := box27686_19_gram1648_leftRows.map Grid.ofRows
private theorem box27686_19_gram1648_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1648_run0 0 0 1 10 (46813935644152) false = box27686_19_gram1648_left := by decide +kernel

private def box27686_19_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1648_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram1648_right : Option (Grid 12) := box27686_19_gram1648_rightRows.map Grid.ofRows
private theorem box27686_19_gram1648_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1648_run0 0 0 1 10 (46813935644152) true = box27686_19_gram1648_right := by decide +kernel

private def box27686_19_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1648_left.bind (run row27686Orientation.signs 32 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372607287a175a1b7817381a08170814081a4715471a271765198319731873190318031849097803270b19391837183708384738173807387a175a1408184904390))).map Grid.toRows)
private def box27686_19_gram1649_run0 : Option (Grid 12) := box27686_19_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1649_run0_eq : (box27686_19_gram1648_left.bind (run row27686Orientation.signs 32 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372607287a175a1b7817381a08170814081a4715471a271765198319731873190318031849097803270b19391837183708384738173807387a175a1408184904390)) = box27686_19_gram1649_run0 := by decide +kernel

private def box27686_19_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1649_run0.bind (run row27686Orientation.signs 32 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372))).map Grid.toRows)
private def box27686_19_gram1649_run32 : Option (Grid 12) := box27686_19_gram1649_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1649_run32_eq : (box27686_19_gram1649_run0.bind (run row27686Orientation.signs 32 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372)) = box27686_19_gram1649_run32 := by decide +kernel

private theorem box27686_19_gram1649_run : box27686_19_gram1648_left.bind (run row27686Orientation.signs 64 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372607287a175a1b7817381a08170814081a4715471a271765198319731873190318031849097803270b19391837183708384738173807387a175a1408184904390) = box27686_19_gram1649_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372607287a175a1b7817381a08170814081a4715471a271765198319731873190318031849097803270b19391837183708384738173807387a175a1408184904390 box27686_19_gram1649_run0_eq (box27686_19_gram1649_run32_eq)

def box27686_19_gram1649 : Tree 12 := .close 64 0x208782b670b2b79287a1b2a1ba81b7817081a271927197318731803192a021a0a9809780b1808640b0986497b197a187a08764a5b09491837183817376536372607287a175a1b7817381a08170814081a4715471a271765198319731873190318031849097803270b19391837183708384738173807387a175a1408184904390
private theorem box27686_19_gram1649_checked : box27686_19_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1648_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1649_run (by decide +kernel)

private def box27686_19_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1648_right.bind (run row27686Orientation.signs 22 0xb197b781b183a0817081b398b193978391837183817387a198319731873190318031a98391837183817387a1))).map Grid.toRows)
private def box27686_19_gram1650_run0 : Option (Grid 12) := box27686_19_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1650_run0_eq : (box27686_19_gram1648_right.bind (run row27686Orientation.signs 22 0xb197b781b183a0817081b398b193978391837183817387a198319731873190318031a98391837183817387a1)) = box27686_19_gram1650_run0 := by decide +kernel

private theorem box27686_19_gram1650_run : box27686_19_gram1648_right.bind (run row27686Orientation.signs 22 0xb197b781b183a0817081b398b193978391837183817387a198319731873190318031a98391837183817387a1) = box27686_19_gram1650_run0 :=
  box27686_19_gram1650_run0_eq

private def box27686_19_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1650_run0 0 0 3 7 (124116208864947) false).map Grid.toRows)
private def box27686_19_gram1650_left : Option (Grid 12) := box27686_19_gram1650_leftRows.map Grid.ofRows
private theorem box27686_19_gram1650_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1650_run0 0 0 3 7 (124116208864947) false = box27686_19_gram1650_left := by decide +kernel

private def box27686_19_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1650_run0 0 0 3 7 (124116208864947) true).map Grid.toRows)
private def box27686_19_gram1650_right : Option (Grid 12) := box27686_19_gram1650_rightRows.map Grid.ofRows
private theorem box27686_19_gram1650_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1650_run0 0 0 3 7 (124116208864947) true = box27686_19_gram1650_right := by decide +kernel

private def box27686_19_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1650_left.bind (run row27686Orientation.signs 16 0xb781b197b183b398978321738073b78170819831873190317031327091838173))).map Grid.toRows)
private def box27686_19_gram1651_run0 : Option (Grid 12) := box27686_19_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1651_run0_eq : (box27686_19_gram1650_left.bind (run row27686Orientation.signs 16 0xb781b197b183b398978321738073b78170819831873190317031327091838173)) = box27686_19_gram1651_run0 := by decide +kernel

private theorem box27686_19_gram1651_run : box27686_19_gram1650_left.bind (run row27686Orientation.signs 16 0xb781b197b183b398978321738073b78170819831873190317031327091838173) = box27686_19_gram1651_run0 :=
  box27686_19_gram1651_run0_eq

private def box27686_19_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1651_run0 0 0 1 10 (58290243255844) false).map Grid.toRows)
private def box27686_19_gram1651_left : Option (Grid 12) := box27686_19_gram1651_leftRows.map Grid.ofRows
private theorem box27686_19_gram1651_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1651_run0 0 0 1 10 (58290243255844) false = box27686_19_gram1651_left := by decide +kernel

private def box27686_19_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1651_run0 0 0 1 10 (58290243255844) true).map Grid.toRows)
private def box27686_19_gram1651_right : Option (Grid 12) := box27686_19_gram1651_rightRows.map Grid.ofRows
private theorem box27686_19_gram1651_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1651_run0 0 0 1 10 (58290243255844) true = box27686_19_gram1651_right := by decide +kernel

private def box27686_19_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1651_left.bind (run row27686Orientation.signs 26 0xb072b2a1ba81b7817081a271703121a0b198b098b1979783718387a1b781a081a2719831973187318031b19791837183817387a1))).map Grid.toRows)
private def box27686_19_gram1652_run0 : Option (Grid 12) := box27686_19_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1652_run0_eq : (box27686_19_gram1651_left.bind (run row27686Orientation.signs 26 0xb072b2a1ba81b7817081a271703121a0b198b098b1979783718387a1b781a081a2719831973187318031b19791837183817387a1)) = box27686_19_gram1652_run0 := by decide +kernel

private theorem box27686_19_gram1652_run : box27686_19_gram1651_left.bind (run row27686Orientation.signs 26 0xb072b2a1ba81b7817081a271703121a0b198b098b1979783718387a1b781a081a2719831973187318031b19791837183817387a1) = box27686_19_gram1652_run0 :=
  box27686_19_gram1652_run0_eq

def box27686_19_gram1652 : Tree 12 := .close 26 0xb072b2a1ba81b7817081a271703121a0b198b098b1979783718387a1b781a081a2719831973187318031b19791837183817387a1
private theorem box27686_19_gram1652_checked : box27686_19_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1651_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1652_run (by decide +kernel)

private def box27686_19_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1651_right.bind (run row27686Orientation.signs 32 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270b297b19797839183718382738173807387a182a1b781a0817081a971a271983187319031703192a021a0a980b1979783918371838173807387a1a081a971a271))).map Grid.toRows)
private def box27686_19_gram1653_run0 : Option (Grid 12) := box27686_19_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1653_run0_eq : (box27686_19_gram1651_right.bind (run row27686Orientation.signs 32 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270b297b19797839183718382738173807387a182a1b781a0817081a971a271983187319031703192a021a0a980b1979783918371838173807387a1a081a971a271)) = box27686_19_gram1653_run0 := by decide +kernel

private def box27686_19_gram1653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1653_run0.bind (run row27686Orientation.signs 32 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270))).map Grid.toRows)
private def box27686_19_gram1653_run32 : Option (Grid 12) := box27686_19_gram1653_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1653_run32_eq : (box27686_19_gram1653_run0.bind (run row27686Orientation.signs 32 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270)) = box27686_19_gram1653_run32 := by decide +kernel

private def box27686_19_gram1653_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1653_run32.bind (run row27686Orientation.signs 15 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273))).map Grid.toRows)
private def box27686_19_gram1653_run64 : Option (Grid 12) := box27686_19_gram1653_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1653_run64_eq : (box27686_19_gram1653_run32.bind (run row27686Orientation.signs 15 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273)) = box27686_19_gram1653_run64 := by decide +kernel

private theorem box27686_19_gram1653_run : box27686_19_gram1651_right.bind (run row27686Orientation.signs 79 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270b297b19797839183718382738173807387a182a1b781a0817081a971a271983187319031703192a021a0a980b1979783918371838173807387a1a081a971a271) = box27686_19_gram1653_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270b297b19797839183718382738173807387a182a1b781a0817081a971a271983187319031703192a021a0a980b1979783918371838173807387a1a081a971a271 box27686_19_gram1653_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270 box27686_19_gram1653_run32_eq (box27686_19_gram1653_run64_eq))

def box27686_19_gram1653 : Tree 12 := .close 79 0xb098b072b78198b0b2a0b1a0ba80b072b781b281ba7121a0b098b1978273b79282a1b781b281a081a27192a021a0a9803270b19797837183827381738073b79287a1b781b281a0817081a971a271983187319031703192a021a0a9803270b297b19797839183718382738173807387a182a1b781a0817081a971a271983187319031703192a021a0a980b1979783918371838173807387a1a081a971a271
private theorem box27686_19_gram1653_checked : box27686_19_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1651_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1653_run (by decide +kernel)

def box27686_19_gram1651 : Tree 12 := .split 16 0xb781b197b183b398978321738073b78170819831873190317031327091838173 1 10 (58290243255844) box27686_19_gram1652 box27686_19_gram1653
private theorem box27686_19_gram1651_checked : box27686_19_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1650_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1651_run box27686_19_gram1651_left_eq box27686_19_gram1651_right_eq box27686_19_gram1652_checked box27686_19_gram1653_checked

private def box27686_19_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1650_right.bind (run row27686Orientation.signs 28 0x907397b2b7817381b2819271827197318731703192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031))).map Grid.toRows)
private def box27686_19_gram1654_run0 : Option (Grid 12) := box27686_19_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1654_run0_eq : (box27686_19_gram1650_right.bind (run row27686Orientation.signs 28 0x907397b2b7817381b2819271827197318731703192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031)) = box27686_19_gram1654_run0 := by decide +kernel

private theorem box27686_19_gram1654_run : box27686_19_gram1650_right.bind (run row27686Orientation.signs 28 0x907397b2b7817381b2819271827197318731703192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031) = box27686_19_gram1654_run0 :=
  box27686_19_gram1654_run0_eq

def box27686_19_gram1654 : Tree 12 := .close 28 0x907397b2b7817381b2819271827197318731703192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031
private theorem box27686_19_gram1654_checked : box27686_19_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1650_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1654_run (by decide +kernel)

def box27686_19_gram1650 : Tree 12 := .split 22 0xb197b781b183a0817081b398b193978391837183817387a198319731873190318031a98391837183817387a1 3 7 (124116208864947) box27686_19_gram1651 box27686_19_gram1654
private theorem box27686_19_gram1650_checked : box27686_19_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1648_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1650_run box27686_19_gram1650_left_eq box27686_19_gram1650_right_eq box27686_19_gram1651_checked box27686_19_gram1654_checked

def box27686_19_gram1648 : Tree 12 := .split 32 0xb18321733270b398b783983190317031918371837083847392738173807387a19830b3a8a387a2877183b083708382738173a0738073914387a1437187317031 1 10 (46813935644152) box27686_19_gram1649 box27686_19_gram1650
private theorem box27686_19_gram1648_checked : box27686_19_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1647_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1648_run box27686_19_gram1648_left_eq box27686_19_gram1648_right_eq box27686_19_gram1649_checked box27686_19_gram1650_checked

private def box27686_19_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1647_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_19_gram1655_run0 : Option (Grid 12) := box27686_19_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1655_run0_eq : (box27686_19_gram1647_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_19_gram1655_run0 := by decide +kernel

private theorem box27686_19_gram1655_run : box27686_19_gram1647_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_19_gram1655_run0 :=
  box27686_19_gram1655_run0_eq

def box27686_19_gram1655 : Tree 12 := .close 1 0x8731
private theorem box27686_19_gram1655_checked : box27686_19_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1647_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1655_run (by decide +kernel)

def box27686_19_gram1647 : Tree 12 := .split 4 0xa3877183817387a1 3 7 (135905824553942) box27686_19_gram1648 box27686_19_gram1655
private theorem box27686_19_gram1647_checked : box27686_19_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1645_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1647_run box27686_19_gram1647_left_eq box27686_19_gram1647_right_eq box27686_19_gram1648_checked box27686_19_gram1655_checked

def box27686_19_gram1645 : Tree 12 := .split 0 0x0 1 7 (-53813768720591) box27686_19_gram1646 box27686_19_gram1647
theorem box27686_19_gram1645_checked : box27686_19_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1644_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1645_run box27686_19_gram1645_left_eq box27686_19_gram1645_right_eq box27686_19_gram1646_checked box27686_19_gram1647_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
