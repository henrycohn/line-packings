module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram56_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031))).map Grid.toRows)
private def box27689_14_gram57_run0 : Option (Grid 12) := box27689_14_gram57_run0Rows.map Grid.ofRows
private theorem box27689_14_gram57_run0_eq : (box27689_14_gram56_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031)) = box27689_14_gram57_run0 := by decide +kernel

private theorem box27689_14_gram57_run : box27689_14_gram56_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031) = box27689_14_gram57_run0 :=
  box27689_14_gram57_run0_eq

private def box27689_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram57_run0 0 0 3 7 (65832250626642) false).map Grid.toRows)
private def box27689_14_gram57_left : Option (Grid 12) := box27689_14_gram57_leftRows.map Grid.ofRows
private theorem box27689_14_gram57_left_eq : splitChild? row27689Orientation.signs box27689_14_gram57_run0 0 0 3 7 (65832250626642) false = box27689_14_gram57_left := by decide +kernel

private def box27689_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram57_run0 0 0 3 7 (65832250626642) true).map Grid.toRows)
private def box27689_14_gram57_right : Option (Grid 12) := box27689_14_gram57_rightRows.map Grid.ofRows
private theorem box27689_14_gram57_right_eq : splitChild? row27689Orientation.signs box27689_14_gram57_run0 0 0 3 7 (65832250626642) true = box27689_14_gram57_right := by decide +kernel

private def box27689_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram57_left.bind (run row27689Orientation.signs 2 0x43a7a387))).map Grid.toRows)
private def box27689_14_gram58_run0 : Option (Grid 12) := box27689_14_gram58_run0Rows.map Grid.ofRows
private theorem box27689_14_gram58_run0_eq : (box27689_14_gram57_left.bind (run row27689Orientation.signs 2 0x43a7a387)) = box27689_14_gram58_run0 := by decide +kernel

private theorem box27689_14_gram58_run : box27689_14_gram57_left.bind (run row27689Orientation.signs 2 0x43a7a387) = box27689_14_gram58_run0 :=
  box27689_14_gram58_run0_eq

private def box27689_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram58_run0 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27689_14_gram58_left : Option (Grid 12) := box27689_14_gram58_leftRows.map Grid.ofRows
private theorem box27689_14_gram58_left_eq : splitChild? row27689Orientation.signs box27689_14_gram58_run0 0 0 1 7 (-61216553046243) false = box27689_14_gram58_left := by decide +kernel

private def box27689_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram58_run0 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27689_14_gram58_right : Option (Grid 12) := box27689_14_gram58_rightRows.map Grid.ofRows
private theorem box27689_14_gram58_right_eq : splitChild? row27689Orientation.signs box27689_14_gram58_run0 0 0 1 7 (-61216553046243) true = box27689_14_gram58_right := by decide +kernel

private def box27689_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram58_left.bind (run row27689Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27689_14_gram59_run0 : Option (Grid 12) := box27689_14_gram59_run0Rows.map Grid.ofRows
private theorem box27689_14_gram59_run0_eq : (box27689_14_gram58_left.bind (run row27689Orientation.signs 1 0x7031)) = box27689_14_gram59_run0 := by decide +kernel

private theorem box27689_14_gram59_run : box27689_14_gram58_left.bind (run row27689Orientation.signs 1 0x7031) = box27689_14_gram59_run0 :=
  box27689_14_gram59_run0_eq

private def box27689_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram59_run0 0 0 3 7 (60313128660647) false).map Grid.toRows)
private def box27689_14_gram59_left : Option (Grid 12) := box27689_14_gram59_leftRows.map Grid.ofRows
private theorem box27689_14_gram59_left_eq : splitChild? row27689Orientation.signs box27689_14_gram59_run0 0 0 3 7 (60313128660647) false = box27689_14_gram59_left := by decide +kernel

private def box27689_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram59_run0 0 0 3 7 (60313128660647) true).map Grid.toRows)
private def box27689_14_gram59_right : Option (Grid 12) := box27689_14_gram59_rightRows.map Grid.ofRows
private theorem box27689_14_gram59_right_eq : splitChild? row27689Orientation.signs box27689_14_gram59_run0 0 0 3 7 (60313128660647) true = box27689_14_gram59_right := by decide +kernel

private def box27689_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram59_left.bind (run row27689Orientation.signs 32 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371403132a0b49084a743a761a5648575a3b0838573a273a173a073904364818671a4718471547153714031327043a7b387a387a18775a3a1738173807343717031))).map Grid.toRows)
private def box27689_14_gram60_run0 : Option (Grid 12) := box27689_14_gram60_run0Rows.map Grid.ofRows
private theorem box27689_14_gram60_run0_eq : (box27689_14_gram59_left.bind (run row27689Orientation.signs 32 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371403132a0b49084a743a761a5648575a3b0838573a273a173a073904364818671a4718471547153714031327043a7b387a387a18775a3a1738173807343717031)) = box27689_14_gram60_run0 := by decide +kernel

private def box27689_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram60_run0.bind (run row27689Orientation.signs 32 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371))).map Grid.toRows)
private def box27689_14_gram60_run32 : Option (Grid 12) := box27689_14_gram60_run32Rows.map Grid.ofRows
private theorem box27689_14_gram60_run32_eq : (box27689_14_gram60_run0.bind (run row27689Orientation.signs 32 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371)) = box27689_14_gram60_run32 := by decide +kernel

private def box27689_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram60_run32.bind (run row27689Orientation.signs 26 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b1766375))).map Grid.toRows)
private def box27689_14_gram60_run64 : Option (Grid 12) := box27689_14_gram60_run64Rows.map Grid.ofRows
private theorem box27689_14_gram60_run64_eq : (box27689_14_gram60_run32.bind (run row27689Orientation.signs 26 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b1766375)) = box27689_14_gram60_run64 := by decide +kernel

private theorem box27689_14_gram60_run : box27689_14_gram59_left.bind (run row27689Orientation.signs 90 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371403132a0b49084a743a761a5648575a3b0838573a273a173a073904364818671a4718471547153714031327043a7b387a387a18775a3a1738173807343717031) = box27689_14_gram60_run64 :=
  run_from_eq row27689Orientation.signs 32 58 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371403132a0b49084a743a761a5648575a3b0838573a273a173a073904364818671a4718471547153714031327043a7b387a387a18775a3a1738173807343717031 box27689_14_gram60_run0_eq (run_from_eq row27689Orientation.signs 32 26 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371 box27689_14_gram60_run32_eq (box27689_14_gram60_run64_eq))

def box27689_14_gram60 : Tree 12 := .close 90 0x70b6b0836083b3726372b0726072763286b176b1b26163b9b1766175b394b1747632b49063b9b07276b19671b26132a0b17663756175b394b193b083a273763263b96375217396719731762132a0b490974063b96175b39440317621b49043a7618586b475a38573a273217391439043a4715371403132a0b49084a743a761a5648575a3b0838573a273a173a073904364818671a4718471547153714031327043a7b387a387a18775a3a1738173807343717031
private theorem box27689_14_gram60_checked : box27689_14_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram60_run (by decide +kernel)

private def box27689_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram59_right.bind (run row27689Orientation.signs 32 0x617576216175762161757621617575a3914353714031762184a743a761a575a3a6536352a471537175a352a3a27382735273a173217353713270b387a38775a36372437170313270))).map Grid.toRows)
private def box27689_14_gram61_run0 : Option (Grid 12) := box27689_14_gram61_run0Rows.map Grid.ofRows
private theorem box27689_14_gram61_run0_eq : (box27689_14_gram59_right.bind (run row27689Orientation.signs 32 0x617576216175762161757621617575a3914353714031762184a743a761a575a3a6536352a471537175a352a3a27382735273a173217353713270b387a38775a36372437170313270)) = box27689_14_gram61_run0 := by decide +kernel

private def box27689_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram61_run0.bind (run row27689Orientation.signs 4 0x6175762161757621))).map Grid.toRows)
private def box27689_14_gram61_run32 : Option (Grid 12) := box27689_14_gram61_run32Rows.map Grid.ofRows
private theorem box27689_14_gram61_run32_eq : (box27689_14_gram61_run0.bind (run row27689Orientation.signs 4 0x6175762161757621)) = box27689_14_gram61_run32 := by decide +kernel

private theorem box27689_14_gram61_run : box27689_14_gram59_right.bind (run row27689Orientation.signs 36 0x617576216175762161757621617575a3914353714031762184a743a761a575a3a6536352a471537175a352a3a27382735273a173217353713270b387a38775a36372437170313270) = box27689_14_gram61_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0x617576216175762161757621617575a3914353714031762184a743a761a575a3a6536352a471537175a352a3a27382735273a173217353713270b387a38775a36372437170313270 box27689_14_gram61_run0_eq (box27689_14_gram61_run32_eq)

private def box27689_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram61_run32 0 0 1 7 (-66622918177499) false).map Grid.toRows)
private def box27689_14_gram61_left : Option (Grid 12) := box27689_14_gram61_leftRows.map Grid.ofRows
private theorem box27689_14_gram61_left_eq : splitChild? row27689Orientation.signs box27689_14_gram61_run32 0 0 1 7 (-66622918177499) false = box27689_14_gram61_left := by decide +kernel

private def box27689_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram61_run32 0 0 1 7 (-66622918177499) true).map Grid.toRows)
private def box27689_14_gram61_right : Option (Grid 12) := box27689_14_gram61_rightRows.map Grid.ofRows
private theorem box27689_14_gram61_right_eq : splitChild? row27689Orientation.signs box27689_14_gram61_run32 0 0 1 7 (-66622918177499) true = box27689_14_gram61_right := by decide +kernel

private def box27689_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram61_left.bind (run row27689Orientation.signs 32 0xb07470b2b072b76276b1b281b2618261b490b1766175b184b08475a382732173b07286b176b184715371b2614031762132a0b4903270b176617575a3b193b08381732173a0738073914390435371437170317621))).map Grid.toRows)
private def box27689_14_gram62_run0 : Option (Grid 12) := box27689_14_gram62_run0Rows.map Grid.ofRows
private theorem box27689_14_gram62_run0_eq : (box27689_14_gram61_left.bind (run row27689Orientation.signs 32 0xb07470b2b072b76276b1b281b2618261b490b1766175b184b08475a382732173b07286b176b184715371b2614031762132a0b4903270b176617575a3b193b08381732173a0738073914390435371437170317621)) = box27689_14_gram62_run0 := by decide +kernel

private def box27689_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram62_run0.bind (run row27689Orientation.signs 10 0xb07470b2b072b76276b1b281b2618261b490b176))).map Grid.toRows)
private def box27689_14_gram62_run32 : Option (Grid 12) := box27689_14_gram62_run32Rows.map Grid.ofRows
private theorem box27689_14_gram62_run32_eq : (box27689_14_gram62_run0.bind (run row27689Orientation.signs 10 0xb07470b2b072b76276b1b281b2618261b490b176)) = box27689_14_gram62_run32 := by decide +kernel

private theorem box27689_14_gram62_run : box27689_14_gram61_left.bind (run row27689Orientation.signs 42 0xb07470b2b072b76276b1b281b2618261b490b1766175b184b08475a382732173b07286b176b184715371b2614031762132a0b4903270b176617575a3b193b08381732173a0738073914390435371437170317621) = box27689_14_gram62_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0xb07470b2b072b76276b1b281b2618261b490b1766175b184b08475a382732173b07286b176b184715371b2614031762132a0b4903270b176617575a3b193b08381732173a0738073914390435371437170317621 box27689_14_gram62_run0_eq (box27689_14_gram62_run32_eq)

def box27689_14_gram62 : Tree 12 := .close 42 0xb07470b2b072b76276b1b281b2618261b490b1766175b184b08475a382732173b07286b176b184715371b2614031762132a0b4903270b176617575a3b193b08381732173a0738073914390435371437170317621
private theorem box27689_14_gram62_checked : box27689_14_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram62_run (by decide +kernel)

private def box27689_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram61_right.bind (run row27689Orientation.signs 32 0x721070b6b076b084608363726072763286b176b1b78184714031862132a0b490327063b9b17663756175b08475a3b193b0838173a073807391439043967153714371973170317621))).map Grid.toRows)
private def box27689_14_gram63_run0 : Option (Grid 12) := box27689_14_gram63_run0Rows.map Grid.ofRows
private theorem box27689_14_gram63_run0_eq : (box27689_14_gram61_right.bind (run row27689Orientation.signs 32 0x721070b6b076b084608363726072763286b176b1b78184714031862132a0b490327063b9b17663756175b08475a3b193b0838173a073807391439043967153714371973170317621)) = box27689_14_gram63_run0 := by decide +kernel

private def box27689_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram63_run0.bind (run row27689Orientation.signs 4 0x721070b6b076b084))).map Grid.toRows)
private def box27689_14_gram63_run32 : Option (Grid 12) := box27689_14_gram63_run32Rows.map Grid.ofRows
private theorem box27689_14_gram63_run32_eq : (box27689_14_gram63_run0.bind (run row27689Orientation.signs 4 0x721070b6b076b084)) = box27689_14_gram63_run32 := by decide +kernel

private theorem box27689_14_gram63_run : box27689_14_gram61_right.bind (run row27689Orientation.signs 36 0x721070b6b076b084608363726072763286b176b1b78184714031862132a0b490327063b9b17663756175b08475a3b193b0838173a073807391439043967153714371973170317621) = box27689_14_gram63_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0x721070b6b076b084608363726072763286b176b1b78184714031862132a0b490327063b9b17663756175b08475a3b193b0838173a073807391439043967153714371973170317621 box27689_14_gram63_run0_eq (box27689_14_gram63_run32_eq)

def box27689_14_gram63 : Tree 12 := .close 36 0x721070b6b076b084608363726072763286b176b1b78184714031862132a0b490327063b9b17663756175b08475a3b193b0838173a073807391439043967153714371973170317621
private theorem box27689_14_gram63_checked : box27689_14_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram63_run (by decide +kernel)

def box27689_14_gram61 : Tree 12 := .split 36 0x617576216175762161757621617575a3914353714031762184a743a761a575a3a6536352a471537175a352a3a27382735273a173217353713270b387a38775a36372437170313270 1 7 (-66622918177499) box27689_14_gram62 box27689_14_gram63
private theorem box27689_14_gram61_checked : box27689_14_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram61_run box27689_14_gram61_left_eq box27689_14_gram61_right_eq box27689_14_gram62_checked box27689_14_gram63_checked

def box27689_14_gram59 : Tree 12 := .split 1 0x7031 3 7 (60313128660647) box27689_14_gram60 box27689_14_gram61
private theorem box27689_14_gram59_checked : box27689_14_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram59_run box27689_14_gram59_left_eq box27689_14_gram59_right_eq box27689_14_gram60_checked box27689_14_gram61_checked

private def box27689_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram58_right.bind (run row27689Orientation.signs 12 0x52737051503175a3537175a3507363725371327075a37031))).map Grid.toRows)
private def box27689_14_gram64_run0 : Option (Grid 12) := box27689_14_gram64_run0Rows.map Grid.ofRows
private theorem box27689_14_gram64_run0_eq : (box27689_14_gram58_right.bind (run row27689Orientation.signs 12 0x52737051503175a3537175a3507363725371327075a37031)) = box27689_14_gram64_run0 := by decide +kernel

private theorem box27689_14_gram64_run : box27689_14_gram58_right.bind (run row27689Orientation.signs 12 0x52737051503175a3537175a3507363725371327075a37031) = box27689_14_gram64_run0 :=
  box27689_14_gram64_run0_eq

private def box27689_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram64_run0 0 0 3 7 (60313128660647) false).map Grid.toRows)
private def box27689_14_gram64_left : Option (Grid 12) := box27689_14_gram64_leftRows.map Grid.ofRows
private theorem box27689_14_gram64_left_eq : splitChild? row27689Orientation.signs box27689_14_gram64_run0 0 0 3 7 (60313128660647) false = box27689_14_gram64_left := by decide +kernel

private def box27689_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram64_run0 0 0 3 7 (60313128660647) true).map Grid.toRows)
private def box27689_14_gram64_right : Option (Grid 12) := box27689_14_gram64_rightRows.map Grid.ofRows
private theorem box27689_14_gram64_right_eq : splitChild? row27689Orientation.signs box27689_14_gram64_run0 0 0 3 7 (60313128660647) true = box27689_14_gram64_right := by decide +kernel

private def box27689_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram64_left.bind (run row27689Orientation.signs 32 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a0735371705197315031762132a0b490617575a3b193b083a273a1732173a0739143762132a043a7b387a38761a5a273a17381732173a0738073a65363525371437170313270))).map Grid.toRows)
private def box27689_14_gram65_run0 : Option (Grid 12) := box27689_14_gram65_run0Rows.map Grid.ofRows
private theorem box27689_14_gram65_run0_eq : (box27689_14_gram64_left.bind (run row27689Orientation.signs 32 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a0735371705197315031762132a0b490617575a3b193b083a273a1732173a0739143762132a043a7b387a38761a5a273a17381732173a0738073a65363525371437170313270)) = box27689_14_gram65_run0 := by decide +kernel

private def box27689_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram65_run0.bind (run row27689Orientation.signs 32 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a07353717051))).map Grid.toRows)
private def box27689_14_gram65_run32 : Option (Grid 12) := box27689_14_gram65_run32Rows.map Grid.ofRows
private theorem box27689_14_gram65_run32_eq : (box27689_14_gram65_run0.bind (run row27689Orientation.signs 32 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a07353717051)) = box27689_14_gram65_run32 := by decide +kernel

private def box27689_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram65_run32.bind (run row27689Orientation.signs 24 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a0))).map Grid.toRows)
private def box27689_14_gram65_run64 : Option (Grid 12) := box27689_14_gram65_run64Rows.map Grid.ofRows
private theorem box27689_14_gram65_run64_eq : (box27689_14_gram65_run32.bind (run row27689Orientation.signs 24 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a0)) = box27689_14_gram65_run64 := by decide +kernel

private theorem box27689_14_gram65_run : box27689_14_gram64_left.bind (run row27689Orientation.signs 88 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a0735371705197315031762132a0b490617575a3b193b083a273a1732173a0739143762132a043a7b387a38761a5a273a17381732173a0738073a65363525371437170313270) = box27689_14_gram65_run64 :=
  run_from_eq row27689Orientation.signs 32 56 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a0735371705197315031762132a0b490617575a3b193b083a273a1732173a0739143762132a043a7b387a38761a5a273a17381732173a0738073a65363525371437170313270 box27689_14_gram65_run0_eq (run_from_eq row27689Orientation.signs 32 24 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a07353717051 box27689_14_gram65_run32_eq (box27689_14_gram65_run64_eq))

def box27689_14_gram65 : Tree 12 := .close 88 0xb2818271b261826121b881b621b6b17661a5b265b193b573b2738273b372b562a652a632763286b176b1b281862132a063b952b6b1756175b26575a3b573b273a273827352732173b562635296715371b261762132a052b6b176617597b475a3b573b273a27352732173a0735371705197315031762132a0b490617575a3b193b083a273a1732173a0739143762132a043a7b387a38761a5a273a17381732173a0738073a65363525371437170313270
private theorem box27689_14_gram65_checked : box27689_14_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram65_run (by decide +kernel)

private def box27689_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram64_right.bind (run row27689Orientation.signs 32 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621762132a0b176617575a3a273827321735371762132a0617575a3b193a2732173a07332a0b387a38761a5a273a1738173a073a653914363525371437170313270))).map Grid.toRows)
private def box27689_14_gram66_run0 : Option (Grid 12) := box27689_14_gram66_run0Rows.map Grid.ofRows
private theorem box27689_14_gram66_run0_eq : (box27689_14_gram64_right.bind (run row27689Orientation.signs 32 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621762132a0b176617575a3a273827321735371762132a0617575a3b193a2732173a07332a0b387a38761a5a273a1738173a073a653914363525371437170313270)) = box27689_14_gram66_run0 := by decide +kernel

private def box27689_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram66_run0.bind (run row27689Orientation.signs 22 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621))).map Grid.toRows)
private def box27689_14_gram66_run32 : Option (Grid 12) := box27689_14_gram66_run32Rows.map Grid.ofRows
private theorem box27689_14_gram66_run32_eq : (box27689_14_gram66_run0.bind (run row27689Orientation.signs 22 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621)) = box27689_14_gram66_run32 := by decide +kernel

private theorem box27689_14_gram66_run : box27689_14_gram64_right.bind (run row27689Orientation.signs 54 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621762132a0b176617575a3a273827321735371762132a0617575a3b193a2732173a07332a0b387a38761a5a273a1738173a073a653914363525371437170313270) = box27689_14_gram66_run32 :=
  run_from_eq row27689Orientation.signs 32 22 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621762132a0b176617575a3a273827321735371762132a0617575a3b193a2732173a07332a0b387a38761a5a273a1738173a073a653914363525371437170313270 box27689_14_gram66_run0_eq (box27689_14_gram66_run32_eq)

def box27689_14_gram66 : Tree 12 := .close 54 0x65727652753276b1b78152b6b1766175763276b1b28163b8b576b17663756175b57382735273217386b18621762132a0b176617575a3a273827321735371762132a0617575a3b193a2732173a07332a0b387a38761a5a273a1738173a073a653914363525371437170313270
private theorem box27689_14_gram66_checked : box27689_14_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram66_run (by decide +kernel)

def box27689_14_gram64 : Tree 12 := .split 12 0x52737051503175a3537175a3507363725371327075a37031 3 7 (60313128660647) box27689_14_gram65 box27689_14_gram66
private theorem box27689_14_gram64_checked : box27689_14_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram64_run box27689_14_gram64_left_eq box27689_14_gram64_right_eq box27689_14_gram65_checked box27689_14_gram66_checked

def box27689_14_gram58 : Tree 12 := .split 2 0x43a7a387 1 7 (-61216553046243) box27689_14_gram59 box27689_14_gram64
private theorem box27689_14_gram58_checked : box27689_14_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram58_run box27689_14_gram58_left_eq box27689_14_gram58_right_eq box27689_14_gram59_checked box27689_14_gram64_checked

private def box27689_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram57_right.bind (run row27689Orientation.signs 2 0x43a7a387))).map Grid.toRows)
private def box27689_14_gram67_run0 : Option (Grid 12) := box27689_14_gram67_run0Rows.map Grid.ofRows
private theorem box27689_14_gram67_run0_eq : (box27689_14_gram57_right.bind (run row27689Orientation.signs 2 0x43a7a387)) = box27689_14_gram67_run0 := by decide +kernel

private theorem box27689_14_gram67_run : box27689_14_gram57_right.bind (run row27689Orientation.signs 2 0x43a7a387) = box27689_14_gram67_run0 :=
  box27689_14_gram67_run0_eq

private def box27689_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram67_run0 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27689_14_gram67_left : Option (Grid 12) := box27689_14_gram67_leftRows.map Grid.ofRows
private theorem box27689_14_gram67_left_eq : splitChild? row27689Orientation.signs box27689_14_gram67_run0 0 0 1 7 (-61216553046243) false = box27689_14_gram67_left := by decide +kernel

private def box27689_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram67_run0 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27689_14_gram67_right : Option (Grid 12) := box27689_14_gram67_rightRows.map Grid.ofRows
private theorem box27689_14_gram67_right_eq : splitChild? row27689Orientation.signs box27689_14_gram67_run0 0 0 1 7 (-61216553046243) true = box27689_14_gram67_right := by decide +kernel

private def box27689_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram67_left.bind (run row27689Orientation.signs 5 0x75a3537175a386717031))).map Grid.toRows)
private def box27689_14_gram68_run0 : Option (Grid 12) := box27689_14_gram68_run0Rows.map Grid.ofRows
private theorem box27689_14_gram68_run0_eq : (box27689_14_gram67_left.bind (run row27689Orientation.signs 5 0x75a3537175a386717031)) = box27689_14_gram68_run0 := by decide +kernel

private theorem box27689_14_gram68_run : box27689_14_gram67_left.bind (run row27689Orientation.signs 5 0x75a3537175a386717031) = box27689_14_gram68_run0 :=
  box27689_14_gram68_run0_eq

private def box27689_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram68_run0 0 0 3 7 (71351372592637) false).map Grid.toRows)
private def box27689_14_gram68_left : Option (Grid 12) := box27689_14_gram68_leftRows.map Grid.ofRows
private theorem box27689_14_gram68_left_eq : splitChild? row27689Orientation.signs box27689_14_gram68_run0 0 0 3 7 (71351372592637) false = box27689_14_gram68_left := by decide +kernel

private def box27689_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram68_run0 0 0 3 7 (71351372592637) true).map Grid.toRows)
private def box27689_14_gram68_right : Option (Grid 12) := box27689_14_gram68_rightRows.map Grid.ofRows
private theorem box27689_14_gram68_right_eq : splitChild? row27689Orientation.signs box27689_14_gram68_run0 0 0 3 7 (71351372592637) true = box27689_14_gram68_right := by decide +kernel

private def box27689_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram68_left.bind (run row27689Orientation.signs 32 0x63b886b1b2618621b176617582617621617586b17621b17661757621617575a353717621617575a3b1938273914353714031762132a043a761a575a3a1732173a073a6536352a4713270b387a387a1875273817363725371437170313270))).map Grid.toRows)
private def box27689_14_gram69_run0 : Option (Grid 12) := box27689_14_gram69_run0Rows.map Grid.ofRows
private theorem box27689_14_gram69_run0_eq : (box27689_14_gram68_left.bind (run row27689Orientation.signs 32 0x63b886b1b2618621b176617582617621617586b17621b17661757621617575a353717621617575a3b1938273914353714031762132a043a761a575a3a1732173a073a6536352a4713270b387a387a1875273817363725371437170313270)) = box27689_14_gram69_run0 := by decide +kernel

private def box27689_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram69_run0.bind (run row27689Orientation.signs 15 0x63b886b1b2618621b176617582617621617586b17621b176617576216175))).map Grid.toRows)
private def box27689_14_gram69_run32 : Option (Grid 12) := box27689_14_gram69_run32Rows.map Grid.ofRows
private theorem box27689_14_gram69_run32_eq : (box27689_14_gram69_run0.bind (run row27689Orientation.signs 15 0x63b886b1b2618621b176617582617621617586b17621b176617576216175)) = box27689_14_gram69_run32 := by decide +kernel

private theorem box27689_14_gram69_run : box27689_14_gram68_left.bind (run row27689Orientation.signs 47 0x63b886b1b2618621b176617582617621617586b17621b17661757621617575a353717621617575a3b1938273914353714031762132a043a761a575a3a1732173a073a6536352a4713270b387a387a1875273817363725371437170313270) = box27689_14_gram69_run32 :=
  run_from_eq row27689Orientation.signs 32 15 0x63b886b1b2618621b176617582617621617586b17621b17661757621617575a353717621617575a3b1938273914353714031762132a043a761a575a3a1732173a073a6536352a4713270b387a387a1875273817363725371437170313270 box27689_14_gram69_run0_eq (box27689_14_gram69_run32_eq)

private def box27689_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram69_run32 0 0 1 7 (-66622918177499) false).map Grid.toRows)
private def box27689_14_gram69_left : Option (Grid 12) := box27689_14_gram69_leftRows.map Grid.ofRows
private theorem box27689_14_gram69_left_eq : splitChild? row27689Orientation.signs box27689_14_gram69_run32 0 0 1 7 (-66622918177499) false = box27689_14_gram69_left := by decide +kernel

private def box27689_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram69_run32 0 0 1 7 (-66622918177499) true).map Grid.toRows)
private def box27689_14_gram69_right : Option (Grid 12) := box27689_14_gram69_rightRows.map Grid.ofRows
private theorem box27689_14_gram69_right_eq : splitChild? row27689Orientation.signs box27689_14_gram69_run32 0 0 1 7 (-66622918177499) true = box27689_14_gram69_right := by decide +kernel

private def box27689_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram69_left.bind (run row27689Orientation.signs 32 0xb16061b860b781b6b186b1766175b184b084b072607286b176b18471b261403186217621b490b176617575a3b193b08381732173807391439043b0725371437170317621))).map Grid.toRows)
private def box27689_14_gram70_run0 : Option (Grid 12) := box27689_14_gram70_run0Rows.map Grid.ofRows
private theorem box27689_14_gram70_run0_eq : (box27689_14_gram69_left.bind (run row27689Orientation.signs 32 0xb16061b860b781b6b186b1766175b184b084b072607286b176b18471b261403186217621b490b176617575a3b193b08381732173807391439043b0725371437170317621)) = box27689_14_gram70_run0 := by decide +kernel

private def box27689_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram70_run0.bind (run row27689Orientation.signs 2 0xb16061b8))).map Grid.toRows)
private def box27689_14_gram70_run32 : Option (Grid 12) := box27689_14_gram70_run32Rows.map Grid.ofRows
private theorem box27689_14_gram70_run32_eq : (box27689_14_gram70_run0.bind (run row27689Orientation.signs 2 0xb16061b8)) = box27689_14_gram70_run32 := by decide +kernel

private theorem box27689_14_gram70_run : box27689_14_gram69_left.bind (run row27689Orientation.signs 34 0xb16061b860b781b6b186b1766175b184b084b072607286b176b18471b261403186217621b490b176617575a3b193b08381732173807391439043b0725371437170317621) = box27689_14_gram70_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0xb16061b860b781b6b186b1766175b184b084b072607286b176b18471b261403186217621b490b176617575a3b193b08381732173807391439043b0725371437170317621 box27689_14_gram70_run0_eq (box27689_14_gram70_run32_eq)

def box27689_14_gram70 : Tree 12 := .close 34 0xb16061b860b781b6b186b1766175b184b084b072607286b176b18471b261403186217621b490b176617575a3b193b08381732173807391439043b0725371437170317621
private theorem box27689_14_gram70_checked : box27689_14_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram70_run (by decide +kernel)

private def box27689_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram69_right.bind (run row27689Orientation.signs 32 0xb08680b460b4b084b06464939683867363726072763286b176b1b7818471403132a0b49032709840b17664856375617575a3b193b08385738173a073807391439043b07276818571847154715371437170317621))).map Grid.toRows)
private def box27689_14_gram71_run0 : Option (Grid 12) := box27689_14_gram71_run0Rows.map Grid.ofRows
private theorem box27689_14_gram71_run0_eq : (box27689_14_gram69_right.bind (run row27689Orientation.signs 32 0xb08680b460b4b084b06464939683867363726072763286b176b1b7818471403132a0b49032709840b17664856375617575a3b193b08385738173a073807391439043b07276818571847154715371437170317621)) = box27689_14_gram71_run0 := by decide +kernel

private def box27689_14_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram71_run0.bind (run row27689Orientation.signs 10 0xb08680b460b4b084b06464939683867363726072))).map Grid.toRows)
private def box27689_14_gram71_run32 : Option (Grid 12) := box27689_14_gram71_run32Rows.map Grid.ofRows
private theorem box27689_14_gram71_run32_eq : (box27689_14_gram71_run0.bind (run row27689Orientation.signs 10 0xb08680b460b4b084b06464939683867363726072)) = box27689_14_gram71_run32 := by decide +kernel

private theorem box27689_14_gram71_run : box27689_14_gram69_right.bind (run row27689Orientation.signs 42 0xb08680b460b4b084b06464939683867363726072763286b176b1b7818471403132a0b49032709840b17664856375617575a3b193b08385738173a073807391439043b07276818571847154715371437170317621) = box27689_14_gram71_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0xb08680b460b4b084b06464939683867363726072763286b176b1b7818471403132a0b49032709840b17664856375617575a3b193b08385738173a073807391439043b07276818571847154715371437170317621 box27689_14_gram71_run0_eq (box27689_14_gram71_run32_eq)

def box27689_14_gram71 : Tree 12 := .close 42 0xb08680b460b4b084b06464939683867363726072763286b176b1b7818471403132a0b49032709840b17664856375617575a3b193b08385738173a073807391439043b07276818571847154715371437170317621
private theorem box27689_14_gram71_checked : box27689_14_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram71_run (by decide +kernel)

def box27689_14_gram69 : Tree 12 := .split 47 0x63b886b1b2618621b176617582617621617586b17621b17661757621617575a353717621617575a3b1938273914353714031762132a043a761a575a3a1732173a073a6536352a4713270b387a387a1875273817363725371437170313270 1 7 (-66622918177499) box27689_14_gram70 box27689_14_gram71
private theorem box27689_14_gram69_checked : box27689_14_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram69_run box27689_14_gram69_left_eq box27689_14_gram69_right_eq box27689_14_gram70_checked box27689_14_gram71_checked

private def box27689_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram68_right.bind (run row27689Orientation.signs 32 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7618575a3b1938573827361732173a073904363528571a47184715371403132a03270b387a387a18775a3b08352738173a0738073914363725371437170313270))).map Grid.toRows)
private def box27689_14_gram72_run0 : Option (Grid 12) := box27689_14_gram72_run0Rows.map Grid.ofRows
private theorem box27689_14_gram72_run0_eq : (box27689_14_gram68_right.bind (run row27689Orientation.signs 32 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7618575a3b1938573827361732173a073904363528571a47184715371403132a03270b387a387a18775a3b08352738173a0738073914363725371437170313270)) = box27689_14_gram72_run0 := by decide +kernel

private def box27689_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram72_run0.bind (run row27689Orientation.signs 32 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7))).map Grid.toRows)
private def box27689_14_gram72_run32 : Option (Grid 12) := box27689_14_gram72_run32Rows.map Grid.ofRows
private theorem box27689_14_gram72_run32_eq : (box27689_14_gram72_run0.bind (run row27689Orientation.signs 32 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7)) = box27689_14_gram72_run32 := by decide +kernel

private def box27689_14_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram72_run32.bind (run row27689Orientation.signs 15 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584))).map Grid.toRows)
private def box27689_14_gram72_run64 : Option (Grid 12) := box27689_14_gram72_run64Rows.map Grid.ofRows
private theorem box27689_14_gram72_run64_eq : (box27689_14_gram72_run32.bind (run row27689Orientation.signs 15 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584)) = box27689_14_gram72_run64 := by decide +kernel

private theorem box27689_14_gram72_run : box27689_14_gram68_right.bind (run row27689Orientation.signs 79 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7618575a3b1938573827361732173a073904363528571a47184715371403132a03270b387a387a18775a3b08352738173a0738073914363725371437170313270) = box27689_14_gram72_run64 :=
  run_from_eq row27689Orientation.signs 32 47 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7618575a3b1938573827361732173a073904363528571a47184715371403132a03270b387a387a18775a3b08352738173a0738073914363725371437170313270 box27689_14_gram72_run0_eq (run_from_eq row27689Orientation.signs 32 15 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7 box27689_14_gram72_run32_eq (box27689_14_gram72_run64_eq))

def box27689_14_gram72 : Tree 12 := .close 79 0x40b9b475b072b562b781b281b5715471b261826152b6b186b1756175b584b184763286b17681b2818621b49063b8b586b1766375617575a385735273b07286b1857154715371b26186217621b176617575a3537176216175762132a084a7618575a3b1938573827361732173a073904363528571a47184715371403132a03270b387a387a18775a3b08352738173a0738073914363725371437170313270
private theorem box27689_14_gram72_checked : box27689_14_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram72_run (by decide +kernel)

def box27689_14_gram68 : Tree 12 := .split 5 0x75a3537175a386717031 3 7 (71351372592637) box27689_14_gram69 box27689_14_gram72
private theorem box27689_14_gram68_checked : box27689_14_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram68_run box27689_14_gram68_left_eq box27689_14_gram68_right_eq box27689_14_gram69_checked box27689_14_gram72_checked

private def box27689_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram67_right.bind (run row27689Orientation.signs 8 0x527375a363725371327075a363717031))).map Grid.toRows)
private def box27689_14_gram73_run0 : Option (Grid 12) := box27689_14_gram73_run0Rows.map Grid.ofRows
private theorem box27689_14_gram73_run0_eq : (box27689_14_gram67_right.bind (run row27689Orientation.signs 8 0x527375a363725371327075a363717031)) = box27689_14_gram73_run0 := by decide +kernel

private theorem box27689_14_gram73_run : box27689_14_gram67_right.bind (run row27689Orientation.signs 8 0x527375a363725371327075a363717031) = box27689_14_gram73_run0 :=
  box27689_14_gram73_run0_eq

private def box27689_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram73_run0 0 0 3 7 (71351372592637) false).map Grid.toRows)
private def box27689_14_gram73_left : Option (Grid 12) := box27689_14_gram73_leftRows.map Grid.ofRows
private theorem box27689_14_gram73_left_eq : splitChild? row27689Orientation.signs box27689_14_gram73_run0 0 0 3 7 (71351372592637) false = box27689_14_gram73_left := by decide +kernel

private def box27689_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram73_run0 0 0 3 7 (71351372592637) true).map Grid.toRows)
private def box27689_14_gram73_right : Option (Grid 12) := box27689_14_gram73_rightRows.map Grid.ofRows
private theorem box27689_14_gram73_right_eq : splitChild? row27689Orientation.signs box27689_14_gram73_run0 0 0 3 7 (71351372592637) true = box27689_14_gram73_right := by decide +kernel

private def box27689_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram73_left.bind (run row27689Orientation.signs 32 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621762132a0b176617575a3a273827321735371762132a0617575a3b193a27361732173a0736352763232a0b387a387a2738173a073914363525371437170313270))).map Grid.toRows)
private def box27689_14_gram74_run0 : Option (Grid 12) := box27689_14_gram74_run0Rows.map Grid.ofRows
private theorem box27689_14_gram74_run0_eq : (box27689_14_gram73_left.bind (run row27689Orientation.signs 32 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621762132a0b176617575a3a273827321735371762132a0617575a3b193a27361732173a0736352763232a0b387a387a2738173a073914363525371437170313270)) = box27689_14_gram74_run0 := by decide +kernel

private def box27689_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram74_run0.bind (run row27689Orientation.signs 29 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621))).map Grid.toRows)
private def box27689_14_gram74_run32 : Option (Grid 12) := box27689_14_gram74_run32Rows.map Grid.ofRows
private theorem box27689_14_gram74_run32_eq : (box27689_14_gram74_run0.bind (run row27689Orientation.signs 29 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621)) = box27689_14_gram74_run32 := by decide +kernel

private theorem box27689_14_gram74_run : box27689_14_gram73_left.bind (run row27689Orientation.signs 61 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621762132a0b176617575a3a273827321735371762132a0617575a3b193a27361732173a0736352763232a0b387a387a2738173a073914363525371437170313270) = box27689_14_gram74_run32 :=
  run_from_eq row27689Orientation.signs 32 29 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621762132a0b176617575a3a273827321735371762132a0617575a3b193a27361732173a0736352763232a0b387a387a2738173a073914363525371437170313270 box27689_14_gram74_run0_eq (box27689_14_gram74_run32_eq)

def box27689_14_gram74 : Tree 12 := .close 61 0x657275627652753276b1b78152b6b576b1766175b193b5735273b372763276b1b781b281b26163b8b176617575a38273217386b1637153718621762132a0b176617575a3a273827321735371762132a0617575a3b193a27361732173a0736352763232a0b387a387a2738173a073914363525371437170313270
private theorem box27689_14_gram74_checked : box27689_14_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram74_run (by decide +kernel)

private def box27689_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram73_right.bind (run row27689Orientation.signs 32 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b1766375617586b186217621b176617575a3a273827321735371762132a0617575a3b193a27361732173a073635276323270b387a38781739143635263715371437170313270))).map Grid.toRows)
private def box27689_14_gram75_run0 : Option (Grid 12) := box27689_14_gram75_run0Rows.map Grid.ofRows
private theorem box27689_14_gram75_run0_eq : (box27689_14_gram73_right.bind (run row27689Orientation.signs 32 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b1766375617586b186217621b176617575a3a273827321735371762132a0617575a3b193a27361732173a073635276323270b387a38781739143635263715371437170313270)) = box27689_14_gram75_run0 := by decide +kernel

private def box27689_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram75_run0.bind (run row27689Orientation.signs 23 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b17663756175))).map Grid.toRows)
private def box27689_14_gram75_run32 : Option (Grid 12) := box27689_14_gram75_run32Rows.map Grid.ofRows
private theorem box27689_14_gram75_run32_eq : (box27689_14_gram75_run0.bind (run row27689Orientation.signs 23 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b17663756175)) = box27689_14_gram75_run32 := by decide +kernel

private theorem box27689_14_gram75_run : box27689_14_gram73_right.bind (run row27689Orientation.signs 55 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b1766375617586b186217621b176617575a3a273827321735371762132a0617575a3b193a27361732173a073635276323270b387a38781739143635263715371437170313270) = box27689_14_gram75_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b1766375617586b186217621b176617575a3a273827321735371762132a0617575a3b193a27361732173a073635276323270b387a38781739143635263715371437170313270 box27689_14_gram75_run0_eq (box27689_14_gram75_run32_eq)

def box27689_14_gram75 : Tree 12 := .close 55 0x106363726072763276b1b78163b8b176617575a3b193763286b176b1b781b3715371862132a063b8b1766375617586b186217621b176617575a3a273827321735371762132a0617575a3b193a27361732173a073635276323270b387a38781739143635263715371437170313270
private theorem box27689_14_gram75_checked : box27689_14_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram75_run (by decide +kernel)

def box27689_14_gram73 : Tree 12 := .split 8 0x527375a363725371327075a363717031 3 7 (71351372592637) box27689_14_gram74 box27689_14_gram75
private theorem box27689_14_gram73_checked : box27689_14_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram73_run box27689_14_gram73_left_eq box27689_14_gram73_right_eq box27689_14_gram74_checked box27689_14_gram75_checked

def box27689_14_gram67 : Tree 12 := .split 2 0x43a7a387 1 7 (-61216553046243) box27689_14_gram68 box27689_14_gram73
private theorem box27689_14_gram67_checked : box27689_14_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram67_run box27689_14_gram67_left_eq box27689_14_gram67_right_eq box27689_14_gram68_checked box27689_14_gram73_checked

def box27689_14_gram57 : Tree 12 := .split 4 0xa471a187a0877031 3 7 (65832250626642) box27689_14_gram58 box27689_14_gram67
theorem box27689_14_gram57_checked : box27689_14_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram57_run box27689_14_gram57_left_eq box27689_14_gram57_right_eq box27689_14_gram58_checked box27689_14_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
