module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram1715_run : box27686_20_gram1714_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1714_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1714_left

private def box27686_20_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1714_left 0 0 1 7 (-53868356143090) false).map Grid.toRows)
private def box27686_20_gram1715_left : Option (Grid 12) := box27686_20_gram1715_leftRows.map Grid.ofRows
private theorem box27686_20_gram1715_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1714_left 0 0 1 7 (-53868356143090) false = box27686_20_gram1715_left := by decide +kernel

private def box27686_20_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1714_left 0 0 1 7 (-53868356143090) true).map Grid.toRows)
private def box27686_20_gram1715_right : Option (Grid 12) := box27686_20_gram1715_rightRows.map Grid.ofRows
private theorem box27686_20_gram1715_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1714_left 0 0 1 7 (-53868356143090) true = box27686_20_gram1715_right := by decide +kernel

private def box27686_20_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1715_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_20_gram1716_run0 : Option (Grid 12) := box27686_20_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1716_run0_eq : (box27686_20_gram1715_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_20_gram1716_run0 := by decide +kernel

private theorem box27686_20_gram1716_run : box27686_20_gram1715_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_20_gram1716_run0 :=
  box27686_20_gram1716_run0_eq

def box27686_20_gram1716 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_20_gram1716_checked : box27686_20_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1715_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1716_run (by decide +kernel)

private def box27686_20_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1715_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_20_gram1717_run0 : Option (Grid 12) := box27686_20_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1717_run0_eq : (box27686_20_gram1715_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_20_gram1717_run0 := by decide +kernel

private theorem box27686_20_gram1717_run : box27686_20_gram1715_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_20_gram1717_run0 :=
  box27686_20_gram1717_run0_eq

private def box27686_20_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1717_run0 0 0 3 7 (136286603127585) false).map Grid.toRows)
private def box27686_20_gram1717_left : Option (Grid 12) := box27686_20_gram1717_leftRows.map Grid.ofRows
private theorem box27686_20_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1717_run0 0 0 3 7 (136286603127585) false = box27686_20_gram1717_left := by decide +kernel

private def box27686_20_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1717_run0 0 0 3 7 (136286603127585) true).map Grid.toRows)
private def box27686_20_gram1717_right : Option (Grid 12) := box27686_20_gram1717_rightRows.map Grid.ofRows
private theorem box27686_20_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1717_run0 0 0 3 7 (136286603127585) true = box27686_20_gram1717_right := by decide +kernel

private def box27686_20_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1717_left.bind (run row27686Orientation.signs 18 0xb183b3989831b7839183817387a19830a287b083927382738173a0738073914343717031))).map Grid.toRows)
private def box27686_20_gram1718_run0 : Option (Grid 12) := box27686_20_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1718_run0_eq : (box27686_20_gram1717_left.bind (run row27686Orientation.signs 18 0xb183b3989831b7839183817387a19830a287b083927382738173a0738073914343717031)) = box27686_20_gram1718_run0 := by decide +kernel

private theorem box27686_20_gram1718_run : box27686_20_gram1717_left.bind (run row27686Orientation.signs 18 0xb183b3989831b7839183817387a19830a287b083927382738173a0738073914343717031) = box27686_20_gram1718_run0 :=
  box27686_20_gram1718_run0_eq

private def box27686_20_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1718_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram1718_left : Option (Grid 12) := box27686_20_gram1718_leftRows.map Grid.ofRows
private theorem box27686_20_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1718_run0 0 0 1 10 (47313374026382) false = box27686_20_gram1718_left := by decide +kernel

private def box27686_20_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1718_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram1718_right : Option (Grid 12) := box27686_20_gram1718_rightRows.map Grid.ofRows
private theorem box27686_20_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1718_run0 0 0 1 10 (47313374026382) true = box27686_20_gram1718_right := by decide +kernel

private def box27686_20_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1718_left.bind (run row27686Orientation.signs 28 0xb072b2a1ba81b781a27121808270b198b098b197978391838173217387a1b7817381708182719831973187318031b19391837183817387a1))).map Grid.toRows)
private def box27686_20_gram1719_run0 : Option (Grid 12) := box27686_20_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1719_run0_eq : (box27686_20_gram1718_left.bind (run row27686Orientation.signs 28 0xb072b2a1ba81b781a27121808270b198b098b197978391838173217387a1b7817381708182719831973187318031b19391837183817387a1)) = box27686_20_gram1719_run0 := by decide +kernel

private theorem box27686_20_gram1719_run : box27686_20_gram1718_left.bind (run row27686Orientation.signs 28 0xb072b2a1ba81b781a27121808270b198b098b197978391838173217387a1b7817381708182719831973187318031b19391837183817387a1) = box27686_20_gram1719_run0 :=
  box27686_20_gram1719_run0_eq

def box27686_20_gram1719 : Tree 12 := .close 28 0xb072b2a1ba81b781a27121808270b198b098b197978391838173217387a1b7817381708182719831973187318031b19391837183817387a1
private theorem box27686_20_gram1719_checked : box27686_20_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1718_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1719_run (by decide +kernel)

private def box27686_20_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1718_right.bind (run row27686Orientation.signs 11 0xa0817081983190318031b193a98391837183817387a1))).map Grid.toRows)
private def box27686_20_gram1720_run0 : Option (Grid 12) := box27686_20_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1720_run0_eq : (box27686_20_gram1718_right.bind (run row27686Orientation.signs 11 0xa0817081983190318031b193a98391837183817387a1)) = box27686_20_gram1720_run0 := by decide +kernel

private theorem box27686_20_gram1720_run : box27686_20_gram1718_right.bind (run row27686Orientation.signs 11 0xa0817081983190318031b193a98391837183817387a1) = box27686_20_gram1720_run0 :=
  box27686_20_gram1720_run0_eq

private def box27686_20_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1720_run0 0 0 3 7 (124456834828302) false).map Grid.toRows)
private def box27686_20_gram1720_left : Option (Grid 12) := box27686_20_gram1720_leftRows.map Grid.ofRows
private theorem box27686_20_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1720_run0 0 0 3 7 (124456834828302) false = box27686_20_gram1720_left := by decide +kernel

private def box27686_20_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1720_run0 0 0 3 7 (124456834828302) true).map Grid.toRows)
private def box27686_20_gram1720_right : Option (Grid 12) := box27686_20_gram1720_rightRows.map Grid.ofRows
private theorem box27686_20_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1720_run0 0 0 3 7 (124456834828302) true = box27686_20_gram1720_right := by decide +kernel

private def box27686_20_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1720_left.bind (run row27686Orientation.signs 21 0xb781b197b781b197b781b18321733270b398978380737081983187319031703191837183817387a18173))).map Grid.toRows)
private def box27686_20_gram1721_run0 : Option (Grid 12) := box27686_20_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1721_run0_eq : (box27686_20_gram1720_left.bind (run row27686Orientation.signs 21 0xb781b197b781b197b781b18321733270b398978380737081983187319031703191837183817387a18173)) = box27686_20_gram1721_run0 := by decide +kernel

private theorem box27686_20_gram1721_run : box27686_20_gram1720_left.bind (run row27686Orientation.signs 21 0xb781b197b781b197b781b18321733270b398978380737081983187319031703191837183817387a18173) = box27686_20_gram1721_run0 :=
  box27686_20_gram1721_run0_eq

private def box27686_20_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1721_run0 0 0 1 10 (58767201607448) false).map Grid.toRows)
private def box27686_20_gram1721_left : Option (Grid 12) := box27686_20_gram1721_leftRows.map Grid.ofRows
private theorem box27686_20_gram1721_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1721_run0 0 0 1 10 (58767201607448) false = box27686_20_gram1721_left := by decide +kernel

private def box27686_20_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1721_run0 0 0 1 10 (58767201607448) true).map Grid.toRows)
private def box27686_20_gram1721_right : Option (Grid 12) := box27686_20_gram1721_rightRows.map Grid.ofRows
private theorem box27686_20_gram1721_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1721_run0 0 0 1 10 (58767201607448) true = box27686_20_gram1721_right := by decide +kernel

private def box27686_20_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1721_left.bind (run row27686Orientation.signs 18 0x90b8b072b2a1ba81b7817081ba71a271983180317031b198b197978391837183817387a1))).map Grid.toRows)
private def box27686_20_gram1722_run0 : Option (Grid 12) := box27686_20_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1722_run0_eq : (box27686_20_gram1721_left.bind (run row27686Orientation.signs 18 0x90b8b072b2a1ba81b7817081ba71a271983180317031b198b197978391837183817387a1)) = box27686_20_gram1722_run0 := by decide +kernel

private theorem box27686_20_gram1722_run : box27686_20_gram1721_left.bind (run row27686Orientation.signs 18 0x90b8b072b2a1ba81b7817081ba71a271983180317031b198b197978391837183817387a1) = box27686_20_gram1722_run0 :=
  box27686_20_gram1722_run0_eq

def box27686_20_gram1722 : Tree 12 := .close 18 0x90b8b072b2a1ba81b7817081ba71a271983180317031b198b197978391837183817387a1
private theorem box27686_20_gram1722_checked : box27686_20_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1721_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1722_run (by decide +kernel)

private def box27686_20_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1721_right.bind (run row27686Orientation.signs 32 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b79287a182a1b781b281a27192a021a0a9803270b297b197a0817081a971a271983187319031703192a021a0a9809183718382738173807387a182a1a081a971a271))).map Grid.toRows)
private def box27686_20_gram1723_run0 : Option (Grid 12) := box27686_20_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1723_run0_eq : (box27686_20_gram1721_right.bind (run row27686Orientation.signs 32 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b79287a182a1b781b281a27192a021a0a9803270b297b197a0817081a971a271983187319031703192a021a0a9809183718382738173807387a182a1a081a971a271)) = box27686_20_gram1723_run0 := by decide +kernel

private def box27686_20_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1723_run0.bind (run row27686Orientation.signs 19 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b792))).map Grid.toRows)
private def box27686_20_gram1723_run32 : Option (Grid 12) := box27686_20_gram1723_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1723_run32_eq : (box27686_20_gram1723_run0.bind (run row27686Orientation.signs 19 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b792)) = box27686_20_gram1723_run32 := by decide +kernel

private theorem box27686_20_gram1723_run : box27686_20_gram1721_right.bind (run row27686Orientation.signs 51 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b79287a182a1b781b281a27192a021a0a9803270b297b197a0817081a971a271983187319031703192a021a0a9809183718382738173807387a182a1a081a971a271) = box27686_20_gram1723_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b79287a182a1b781b281a27192a021a0a9803270b297b197a0817081a971a271983187319031703192a021a0a9809183718382738173807387a182a1a081a971a271 box27686_20_gram1723_run0_eq (box27686_20_gram1723_run32_eq)

def box27686_20_gram1723 : Tree 12 := .close 51 0x98b0b072b2817081b780b198b098b1978073b792b072b781b28192a021a0b19771838273b79287a182a1b781b281a27192a021a0a9803270b297b197a0817081a971a271983187319031703192a021a0a9809183718382738173807387a182a1a081a971a271
private theorem box27686_20_gram1723_checked : box27686_20_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1721_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1723_run (by decide +kernel)

def box27686_20_gram1721 : Tree 12 := .split 21 0xb781b197b781b197b781b18321733270b398978380737081983187319031703191837183817387a18173 1 10 (58767201607448) box27686_20_gram1722 box27686_20_gram1723
private theorem box27686_20_gram1721_checked : box27686_20_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1720_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1721_run box27686_20_gram1721_left_eq box27686_20_gram1721_right_eq box27686_20_gram1722_checked box27686_20_gram1723_checked

private def box27686_20_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1720_right.bind (run row27686Orientation.signs 31 0x907397b2b7817381b28170819271827197318731703192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031))).map Grid.toRows)
private def box27686_20_gram1724_run0 : Option (Grid 12) := box27686_20_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1724_run0_eq : (box27686_20_gram1720_right.bind (run row27686Orientation.signs 31 0x907397b2b7817381b28170819271827197318731703192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031)) = box27686_20_gram1724_run0 := by decide +kernel

private theorem box27686_20_gram1724_run : box27686_20_gram1720_right.bind (run row27686Orientation.signs 31 0x907397b2b7817381b28170819271827197318731703192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031) = box27686_20_gram1724_run0 :=
  box27686_20_gram1724_run0_eq

def box27686_20_gram1724 : Tree 12 := .close 31 0x907397b2b7817381b28170819271827197318731703192a0a9802180a2708270983082a7b197a087978391837183708381738073b781a971973187317031
private theorem box27686_20_gram1724_checked : box27686_20_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1720_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1724_run (by decide +kernel)

def box27686_20_gram1720 : Tree 12 := .split 11 0xa0817081983190318031b193a98391837183817387a1 3 7 (124456834828302) box27686_20_gram1721 box27686_20_gram1724
private theorem box27686_20_gram1720_checked : box27686_20_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1718_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1720_run box27686_20_gram1720_left_eq box27686_20_gram1720_right_eq box27686_20_gram1721_checked box27686_20_gram1724_checked

def box27686_20_gram1718 : Tree 12 := .split 18 0xb183b3989831b7839183817387a19830a287b083927382738173a0738073914343717031 1 10 (47313374026382) box27686_20_gram1719 box27686_20_gram1720
private theorem box27686_20_gram1718_checked : box27686_20_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1717_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1718_run box27686_20_gram1718_left_eq box27686_20_gram1718_right_eq box27686_20_gram1719_checked box27686_20_gram1720_checked

private def box27686_20_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1717_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_20_gram1725_run0 : Option (Grid 12) := box27686_20_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1725_run0_eq : (box27686_20_gram1717_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_20_gram1725_run0 := by decide +kernel

private theorem box27686_20_gram1725_run : box27686_20_gram1717_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_20_gram1725_run0 :=
  box27686_20_gram1725_run0_eq

def box27686_20_gram1725 : Tree 12 := .close 1 0x8731
private theorem box27686_20_gram1725_checked : box27686_20_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1717_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1725_run (by decide +kernel)

def box27686_20_gram1717 : Tree 12 := .split 3 0xa387718387a1 3 7 (136286603127585) box27686_20_gram1718 box27686_20_gram1725
private theorem box27686_20_gram1717_checked : box27686_20_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1715_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1717_run box27686_20_gram1717_left_eq box27686_20_gram1717_right_eq box27686_20_gram1718_checked box27686_20_gram1725_checked

def box27686_20_gram1715 : Tree 12 := .split 0 0x0 1 7 (-53868356143090) box27686_20_gram1716 box27686_20_gram1717
theorem box27686_20_gram1715_checked : box27686_20_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1714_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1715_run box27686_20_gram1715_left_eq box27686_20_gram1715_right_eq box27686_20_gram1716_checked box27686_20_gram1717_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
