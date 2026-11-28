module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram528_right.bind (run row27686Orientation.signs 18 0x43a72173713275a1a3712130321021732130321021732130321021732130321021733210))).map Grid.toRows)
private def box27686_18_gram538_run0 : Option (Grid 12) := box27686_18_gram538_run0Rows.map Grid.ofRows
private theorem box27686_18_gram538_run0_eq : (box27686_18_gram528_right.bind (run row27686Orientation.signs 18 0x43a72173713275a1a3712130321021732130321021732130321021732130321021733210)) = box27686_18_gram538_run0 := by decide +kernel

private theorem box27686_18_gram538_run : box27686_18_gram528_right.bind (run row27686Orientation.signs 18 0x43a72173713275a1a3712130321021732130321021732130321021732130321021733210) = box27686_18_gram538_run0 :=
  box27686_18_gram538_run0_eq

private def box27686_18_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram538_run0 0 0 1 7 (-49061959971880) false).map Grid.toRows)
private def box27686_18_gram538_left : Option (Grid 12) := box27686_18_gram538_leftRows.map Grid.ofRows
private theorem box27686_18_gram538_left_eq : splitChild? row27686Orientation.signs box27686_18_gram538_run0 0 0 1 7 (-49061959971880) false = box27686_18_gram538_left := by decide +kernel

private def box27686_18_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram538_run0 0 0 1 7 (-49061959971880) true).map Grid.toRows)
private def box27686_18_gram538_right : Option (Grid 12) := box27686_18_gram538_rightRows.map Grid.ofRows
private theorem box27686_18_gram538_right_eq : splitChild? row27686Orientation.signs box27686_18_gram538_run0 0 0 1 7 (-49061959971880) true = box27686_18_gram538_right := by decide +kernel

private def box27686_18_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram538_left.bind (run row27686Orientation.signs 10 0xa6536352527353719541637275a1547192303210))).map Grid.toRows)
private def box27686_18_gram539_run0 : Option (Grid 12) := box27686_18_gram539_run0Rows.map Grid.ofRows
private theorem box27686_18_gram539_run0_eq : (box27686_18_gram538_left.bind (run row27686Orientation.signs 10 0xa6536352527353719541637275a1547192303210)) = box27686_18_gram539_run0 := by decide +kernel

private theorem box27686_18_gram539_run : box27686_18_gram538_left.bind (run row27686Orientation.signs 10 0xa6536352527353719541637275a1547192303210) = box27686_18_gram539_run0 :=
  box27686_18_gram539_run0_eq

private def box27686_18_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram539_run0 0 0 1 10 (130775807053654) false).map Grid.toRows)
private def box27686_18_gram539_left : Option (Grid 12) := box27686_18_gram539_leftRows.map Grid.ofRows
private theorem box27686_18_gram539_left_eq : splitChild? row27686Orientation.signs box27686_18_gram539_run0 0 0 1 10 (130775807053654) false = box27686_18_gram539_left := by decide +kernel

private def box27686_18_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram539_run0 0 0 1 10 (130775807053654) true).map Grid.toRows)
private def box27686_18_gram539_right : Option (Grid 12) := box27686_18_gram539_rightRows.map Grid.ofRows
private theorem box27686_18_gram539_right_eq : splitChild? row27686Orientation.signs box27686_18_gram539_run0 0 0 1 10 (130775807053654) true = box27686_18_gram539_right := by decide +kernel

private def box27686_18_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram539_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_18_gram540_run0 : Option (Grid 12) := box27686_18_gram540_run0Rows.map Grid.ofRows
private theorem box27686_18_gram540_run0_eq : (box27686_18_gram539_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_18_gram540_run0 := by decide +kernel

private theorem box27686_18_gram540_run : box27686_18_gram539_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_18_gram540_run0 :=
  box27686_18_gram540_run0_eq

private def box27686_18_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram540_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram540_left : Option (Grid 12) := box27686_18_gram540_leftRows.map Grid.ofRows
private theorem box27686_18_gram540_left_eq : splitChild? row27686Orientation.signs box27686_18_gram540_run0 0 0 3 7 (4846927394696) false = box27686_18_gram540_left := by decide +kernel

private def box27686_18_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram540_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram540_right : Option (Grid 12) := box27686_18_gram540_rightRows.map Grid.ofRows
private theorem box27686_18_gram540_right_eq : splitChild? row27686Orientation.signs box27686_18_gram540_run0 0 0 3 7 (4846927394696) true = box27686_18_gram540_right := by decide +kernel

private def box27686_18_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram540_left.bind (run row27686Orientation.signs 23 0x2130321061a52173a6212130321061a5a2732173a6212130321061a5a27321732130321087a3217376537032a371))).map Grid.toRows)
private def box27686_18_gram541_run0 : Option (Grid 12) := box27686_18_gram541_run0Rows.map Grid.ofRows
private theorem box27686_18_gram541_run0_eq : (box27686_18_gram540_left.bind (run row27686Orientation.signs 23 0x2130321061a52173a6212130321061a5a2732173a6212130321061a5a27321732130321087a3217376537032a371)) = box27686_18_gram541_run0 := by decide +kernel

private theorem box27686_18_gram541_run : box27686_18_gram540_left.bind (run row27686Orientation.signs 23 0x2130321061a52173a6212130321061a5a2732173a6212130321061a5a27321732130321087a3217376537032a371) = box27686_18_gram541_run0 :=
  box27686_18_gram541_run0_eq

private def box27686_18_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram541_run0 0 0 1 7 (-59187198090955) false).map Grid.toRows)
private def box27686_18_gram541_left : Option (Grid 12) := box27686_18_gram541_leftRows.map Grid.ofRows
private theorem box27686_18_gram541_left_eq : splitChild? row27686Orientation.signs box27686_18_gram541_run0 0 0 1 7 (-59187198090955) false = box27686_18_gram541_left := by decide +kernel

private def box27686_18_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram541_run0 0 0 1 7 (-59187198090955) true).map Grid.toRows)
private def box27686_18_gram541_right : Option (Grid 12) := box27686_18_gram541_rightRows.map Grid.ofRows
private theorem box27686_18_gram541_right_eq : splitChild? row27686Orientation.signs box27686_18_gram541_run0 0 0 1 7 (-59187198090955) true = box27686_18_gram541_right := by decide +kernel

private def box27686_18_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram541_left.bind (run row27686Orientation.signs 32 0x604160216490619096b898b6967164719731862160219840914061a5849382738173807398539543763285718471547153714031a62184a764a587a375a3a27391436072a4715471a371537143717031a62176216321))).map Grid.toRows)
private def box27686_18_gram542_run0 : Option (Grid 12) := box27686_18_gram542_run0Rows.map Grid.ofRows
private theorem box27686_18_gram542_run0_eq : (box27686_18_gram541_left.bind (run row27686Orientation.signs 32 0x604160216490619096b898b6967164719731862160219840914061a5849382738173807398539543763285718471547153714031a62184a764a587a375a3a27391436072a4715471a371537143717031a62176216321)) = box27686_18_gram542_run0 := by decide +kernel

private def box27686_18_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram542_run0.bind (run row27686Orientation.signs 11 0x604160216490619096b898b696716471973186216021))).map Grid.toRows)
private def box27686_18_gram542_run32 : Option (Grid 12) := box27686_18_gram542_run32Rows.map Grid.ofRows
private theorem box27686_18_gram542_run32_eq : (box27686_18_gram542_run0.bind (run row27686Orientation.signs 11 0x604160216490619096b898b696716471973186216021)) = box27686_18_gram542_run32 := by decide +kernel

private theorem box27686_18_gram542_run : box27686_18_gram541_left.bind (run row27686Orientation.signs 43 0x604160216490619096b898b6967164719731862160219840914061a5849382738173807398539543763285718471547153714031a62184a764a587a375a3a27391436072a4715471a371537143717031a62176216321) = box27686_18_gram542_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x604160216490619096b898b6967164719731862160219840914061a5849382738173807398539543763285718471547153714031a62184a764a587a375a3a27391436072a4715471a371537143717031a62176216321 box27686_18_gram542_run0_eq (box27686_18_gram542_run32_eq)

def box27686_18_gram542 : Tree 12 := .close 43 0x604160216490619096b898b6967164719731862160219840914061a5849382738173807398539543763285718471547153714031a62184a764a587a375a3a27391436072a4715471a371537143717031a62176216321
private theorem box27686_18_gram542_checked : box27686_18_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram542_run (by decide +kernel)

private def box27686_18_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram541_right.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a384938273217380739853954360728432703286718571547153718271427142314031a62176216021213096103210617587a375a3a2738273217391436072763287a175a1a371637153714371703176213210))).map Grid.toRows)
private def box27686_18_gram543_run0 : Option (Grid 12) := box27686_18_gram543_run0Rows.map Grid.ofRows
private theorem box27686_18_gram543_run0_eq : (box27686_18_gram541_right.bind (run row27686Orientation.signs 32 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a384938273217380739853954360728432703286718571547153718271427142314031a62176216021213096103210617587a375a3a2738273217391436072763287a175a1a371637153714371703176213210)) = box27686_18_gram543_run0 := by decide +kernel

private def box27686_18_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram543_run0.bind (run row27686Orientation.signs 25 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a3849382732173807398539543607284327032))).map Grid.toRows)
private def box27686_18_gram543_run32 : Option (Grid 12) := box27686_18_gram543_run32Rows.map Grid.ofRows
private theorem box27686_18_gram543_run32_eq : (box27686_18_gram543_run0.bind (run row27686Orientation.signs 25 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a3849382732173807398539543607284327032)) = box27686_18_gram543_run32 := by decide +kernel

private theorem box27686_18_gram543_run : box27686_18_gram541_right.bind (run row27686Orientation.signs 57 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a384938273217380739853954360728432703286718571547153718271427142314031a62176216021213096103210617587a375a3a2738273217391436072763287a175a1a371637153714371703176213210) = box27686_18_gram543_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a384938273217380739853954360728432703286718571547153718271427142314031a62176216021213096103210617587a375a3a2738273217391436072763287a175a1a371637153714371703176213210 box27686_18_gram543_run0_eq (box27686_18_gram543_run32_eq)

def box27686_18_gram543 : Tree 12 := .close 57 0x5362321063b996b8b39898b652738621984021309610321086b998b661a575a384938273217380739853954360728432703286718571547153718271427142314031a62176216021213096103210617587a375a3a2738273217391436072763287a175a1a371637153714371703176213210
private theorem box27686_18_gram543_checked : box27686_18_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram543_run (by decide +kernel)

def box27686_18_gram541 : Tree 12 := .split 23 0x2130321061a52173a6212130321061a5a2732173a6212130321061a5a27321732130321087a3217376537032a371 1 7 (-59187198090955) box27686_18_gram542 box27686_18_gram543
private theorem box27686_18_gram541_checked : box27686_18_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram541_run box27686_18_gram541_left_eq box27686_18_gram541_right_eq box27686_18_gram542_checked box27686_18_gram543_checked

private def box27686_18_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram540_right.bind (run row27686Orientation.signs 14 0x61a5a6212130321061a5a6212130321061a5a2734031217376534371))).map Grid.toRows)
private def box27686_18_gram544_run0 : Option (Grid 12) := box27686_18_gram544_run0Rows.map Grid.ofRows
private theorem box27686_18_gram544_run0_eq : (box27686_18_gram540_right.bind (run row27686Orientation.signs 14 0x61a5a6212130321061a5a6212130321061a5a2734031217376534371)) = box27686_18_gram544_run0 := by decide +kernel

private theorem box27686_18_gram544_run : box27686_18_gram540_right.bind (run row27686Orientation.signs 14 0x61a5a6212130321061a5a6212130321061a5a2734031217376534371) = box27686_18_gram544_run0 :=
  box27686_18_gram544_run0_eq

private def box27686_18_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram544_run0 0 0 1 7 (-59187198090955) false).map Grid.toRows)
private def box27686_18_gram544_left : Option (Grid 12) := box27686_18_gram544_leftRows.map Grid.ofRows
private theorem box27686_18_gram544_left_eq : splitChild? row27686Orientation.signs box27686_18_gram544_run0 0 0 1 7 (-59187198090955) false = box27686_18_gram544_left := by decide +kernel

private def box27686_18_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram544_run0 0 0 1 7 (-59187198090955) true).map Grid.toRows)
private def box27686_18_gram544_right : Option (Grid 12) := box27686_18_gram544_rightRows.map Grid.ofRows
private theorem box27686_18_gram544_right_eq : splitChild? row27686Orientation.signs box27686_18_gram544_run0 0 0 1 7 (-59187198090955) true = box27686_18_gram544_right := by decide +kernel

private def box27686_18_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram544_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696719731862163219840914061a582a3849382738173807384714031a621984084a787a380a3a273a07380739143a4718471a371437170317621))).map Grid.toRows)
private def box27686_18_gram545_run0 : Option (Grid 12) := box27686_18_gram545_run0Rows.map Grid.ofRows
private theorem box27686_18_gram545_run0_eq : (box27686_18_gram544_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696719731862163219840914061a582a3849382738173807384714031a621984084a787a380a3a273a07380739143a4718471a371437170317621)) = box27686_18_gram545_run0 := by decide +kernel

private def box27686_18_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram545_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_18_gram545_run32 : Option (Grid 12) := box27686_18_gram545_run32Rows.map Grid.ofRows
private theorem box27686_18_gram545_run32_eq : (box27686_18_gram545_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_18_gram545_run32 := by decide +kernel

private theorem box27686_18_gram545_run : box27686_18_gram544_left.bind (run row27686Orientation.signs 33 0x63b996b8b39898b696719731862163219840914061a582a3849382738173807384714031a621984084a787a380a3a273a07380739143a4718471a371437170317621) = box27686_18_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b696719731862163219840914061a582a3849382738173807384714031a621984084a787a380a3a273a07380739143a4718471a371437170317621 box27686_18_gram545_run0_eq (box27686_18_gram545_run32_eq)

def box27686_18_gram545 : Tree 12 := .close 33 0x63b996b8b39898b696719731862163219840914061a582a3849382738173807384714031a621984084a787a380a3a273a07380739143a4718471a371437170317621
private theorem box27686_18_gram545_checked : box27686_18_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram545_run (by decide +kernel)

private def box27686_18_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram544_right.bind (run row27686Orientation.signs 32 0x64316321649063b996b8b39898b661a5967164719731a621862176216021984091402130321061a582a38493a2738273817321738073985395438571547153714031a6212130321084a764a587a375a3a2732173914387a1a471a3714371))).map Grid.toRows)
private def box27686_18_gram546_run0 : Option (Grid 12) := box27686_18_gram546_run0Rows.map Grid.ofRows
private theorem box27686_18_gram546_run0_eq : (box27686_18_gram544_right.bind (run row27686Orientation.signs 32 0x64316321649063b996b8b39898b661a5967164719731a621862176216021984091402130321061a582a38493a2738273817321738073985395438571547153714031a6212130321084a764a587a375a3a2732173914387a1a471a3714371)) = box27686_18_gram546_run0 := by decide +kernel

private def box27686_18_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram546_run0.bind (run row27686Orientation.signs 15 0x64316321649063b996b8b39898b661a5967164719731a621862176216021))).map Grid.toRows)
private def box27686_18_gram546_run32 : Option (Grid 12) := box27686_18_gram546_run32Rows.map Grid.ofRows
private theorem box27686_18_gram546_run32_eq : (box27686_18_gram546_run0.bind (run row27686Orientation.signs 15 0x64316321649063b996b8b39898b661a5967164719731a621862176216021)) = box27686_18_gram546_run32 := by decide +kernel

private theorem box27686_18_gram546_run : box27686_18_gram544_right.bind (run row27686Orientation.signs 47 0x64316321649063b996b8b39898b661a5967164719731a621862176216021984091402130321061a582a38493a2738273817321738073985395438571547153714031a6212130321084a764a587a375a3a2732173914387a1a471a3714371) = box27686_18_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x64316321649063b996b8b39898b661a5967164719731a621862176216021984091402130321061a582a38493a2738273817321738073985395438571547153714031a6212130321084a764a587a375a3a2732173914387a1a471a3714371 box27686_18_gram546_run0_eq (box27686_18_gram546_run32_eq)

def box27686_18_gram546 : Tree 12 := .close 47 0x64316321649063b996b8b39898b661a5967164719731a621862176216021984091402130321061a582a38493a2738273817321738073985395438571547153714031a6212130321084a764a587a375a3a2732173914387a1a471a3714371
private theorem box27686_18_gram546_checked : box27686_18_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram546_run (by decide +kernel)

def box27686_18_gram544 : Tree 12 := .split 14 0x61a5a6212130321061a5a6212130321061a5a2734031217376534371 1 7 (-59187198090955) box27686_18_gram545 box27686_18_gram546
private theorem box27686_18_gram544_checked : box27686_18_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram544_run box27686_18_gram544_left_eq box27686_18_gram544_right_eq box27686_18_gram545_checked box27686_18_gram546_checked

def box27686_18_gram540 : Tree 12 := .split 1 0x87a1 3 7 (4846927394696) box27686_18_gram541 box27686_18_gram544
private theorem box27686_18_gram540_checked : box27686_18_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram539_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram540_run box27686_18_gram540_left_eq box27686_18_gram540_right_eq box27686_18_gram541_checked box27686_18_gram544_checked

private def box27686_18_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram539_right.bind (run row27686Orientation.signs 4 0x7653a95375a1a471))).map Grid.toRows)
private def box27686_18_gram547_run0 : Option (Grid 12) := box27686_18_gram547_run0Rows.map Grid.ofRows
private theorem box27686_18_gram547_run0_eq : (box27686_18_gram539_right.bind (run row27686Orientation.signs 4 0x7653a95375a1a471)) = box27686_18_gram547_run0 := by decide +kernel

private theorem box27686_18_gram547_run : box27686_18_gram539_right.bind (run row27686Orientation.signs 4 0x7653a95375a1a471) = box27686_18_gram547_run0 :=
  box27686_18_gram547_run0_eq

private def box27686_18_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram547_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram547_left : Option (Grid 12) := box27686_18_gram547_leftRows.map Grid.ofRows
private theorem box27686_18_gram547_left_eq : splitChild? row27686Orientation.signs box27686_18_gram547_run0 0 0 3 7 (4846927394696) false = box27686_18_gram547_left := by decide +kernel

private def box27686_18_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram547_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram547_right : Option (Grid 12) := box27686_18_gram547_rightRows.map Grid.ofRows
private theorem box27686_18_gram547_right_eq : splitChild? row27686Orientation.signs box27686_18_gram547_run0 0 0 3 7 (4846927394696) true = box27686_18_gram547_right := by decide +kernel

private def box27686_18_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram547_left.bind (run row27686Orientation.signs 30 0x2130321061a5a273827321737032a6212130321061a575a3a2732173a6212130321061a521733210a273217340312130321087a32173a37153714371))).map Grid.toRows)
private def box27686_18_gram548_run0 : Option (Grid 12) := box27686_18_gram548_run0Rows.map Grid.ofRows
private theorem box27686_18_gram548_run0_eq : (box27686_18_gram547_left.bind (run row27686Orientation.signs 30 0x2130321061a5a273827321737032a6212130321061a575a3a2732173a6212130321061a521733210a273217340312130321087a32173a37153714371)) = box27686_18_gram548_run0 := by decide +kernel

private theorem box27686_18_gram548_run : box27686_18_gram547_left.bind (run row27686Orientation.signs 30 0x2130321061a5a273827321737032a6212130321061a575a3a2732173a6212130321061a521733210a273217340312130321087a32173a37153714371) = box27686_18_gram548_run0 :=
  box27686_18_gram548_run0_eq

private def box27686_18_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram548_run0 0 0 1 7 (-59187198090955) false).map Grid.toRows)
private def box27686_18_gram548_left : Option (Grid 12) := box27686_18_gram548_leftRows.map Grid.ofRows
private theorem box27686_18_gram548_left_eq : splitChild? row27686Orientation.signs box27686_18_gram548_run0 0 0 1 7 (-59187198090955) false = box27686_18_gram548_left := by decide +kernel

private def box27686_18_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram548_run0 0 0 1 7 (-59187198090955) true).map Grid.toRows)
private def box27686_18_gram548_right : Option (Grid 12) := box27686_18_gram548_rightRows.map Grid.ofRows
private theorem box27686_18_gram548_right_eq : splitChild? row27686Orientation.signs box27686_18_gram548_run0 0 0 1 7 (-59187198090955) true = box27686_18_gram548_right := by decide +kernel

private def box27686_18_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram548_left.bind (run row27686Orientation.signs 32 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031a62186216321a940961061a587a375a38573a27382735273a073507391436072843275a164a182a1a4716471a37153714371427142317031a621762160213210))).map Grid.toRows)
private def box27686_18_gram549_run0 : Option (Grid 12) := box27686_18_gram549_run0Rows.map Grid.ofRows
private theorem box27686_18_gram549_run0_eq : (box27686_18_gram548_left.bind (run row27686Orientation.signs 32 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031a62186216321a940961061a587a375a38573a27382735273a073507391436072843275a164a182a1a4716471a37153714371427142317031a621762160213210)) = box27686_18_gram549_run0 := by decide +kernel

private def box27686_18_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram549_run0.bind (run row27686Orientation.signs 32 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031))).map Grid.toRows)
private def box27686_18_gram549_run32 : Option (Grid 12) := box27686_18_gram549_run32Rows.map Grid.ofRows
private theorem box27686_18_gram549_run32_eq : (box27686_18_gram549_run0.bind (run row27686Orientation.signs 32 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031)) = box27686_18_gram549_run32 := by decide +kernel

private def box27686_18_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram549_run32.bind (run row27686Orientation.signs 1 0x6490))).map Grid.toRows)
private def box27686_18_gram549_run64 : Option (Grid 12) := box27686_18_gram549_run64Rows.map Grid.ofRows
private theorem box27686_18_gram549_run64_eq : (box27686_18_gram549_run32.bind (run row27686Orientation.signs 1 0x6490)) = box27686_18_gram549_run64 := by decide +kernel

private theorem box27686_18_gram549_run : box27686_18_gram548_left.bind (run row27686Orientation.signs 65 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031a62186216321a940961061a587a375a38573a27382735273a073507391436072843275a164a182a1a4716471a37153714371427142317031a621762160213210) = box27686_18_gram549_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031a62186216321a940961061a587a375a38573a27382735273a073507391436072843275a164a182a1a4716471a37153714371427142317031a621762160213210 box27686_18_gram549_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031 box27686_18_gram549_run32_eq (box27686_18_gram549_run64_eq))

def box27686_18_gram549 : Tree 12 := .close 65 0x6490961096b898b690a3a98360526471a051503186219840961086b998b661a590a384938273527380735073985395436052763282a1847154715371a05150314031a62186216321a940961061a587a375a38573a27382735273a073507391436072843275a164a182a1a4716471a37153714371427142317031a621762160213210
private theorem box27686_18_gram549_checked : box27686_18_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram549_run (by decide +kernel)

private def box27686_18_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram548_right.bind (run row27686Orientation.signs 27 0x32656394649352736372647176212130961032106375617575a3217391436072763264a1a4716471a3716371537143717031a6217621))).map Grid.toRows)
private def box27686_18_gram550_run0 : Option (Grid 12) := box27686_18_gram550_run0Rows.map Grid.ofRows
private theorem box27686_18_gram550_run0_eq : (box27686_18_gram548_right.bind (run row27686Orientation.signs 27 0x32656394649352736372647176212130961032106375617575a3217391436072763264a1a4716471a3716371537143717031a6217621)) = box27686_18_gram550_run0 := by decide +kernel

private theorem box27686_18_gram550_run : box27686_18_gram548_right.bind (run row27686Orientation.signs 27 0x32656394649352736372647176212130961032106375617575a3217391436072763264a1a4716471a3716371537143717031a6217621) = box27686_18_gram550_run0 :=
  box27686_18_gram550_run0_eq

def box27686_18_gram550 : Tree 12 := .close 27 0x32656394649352736372647176212130961032106375617575a3217391436072763264a1a4716471a3716371537143717031a6217621
private theorem box27686_18_gram550_checked : box27686_18_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram548_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram550_run (by decide +kernel)

def box27686_18_gram548 : Tree 12 := .split 30 0x2130321061a5a273827321737032a6212130321061a575a3a2732173a6212130321061a521733210a273217340312130321087a32173a37153714371 1 7 (-59187198090955) box27686_18_gram549 box27686_18_gram550
private theorem box27686_18_gram548_checked : box27686_18_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram547_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram548_run box27686_18_gram548_left_eq box27686_18_gram548_right_eq box27686_18_gram549_checked box27686_18_gram550_checked

private def box27686_18_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram547_right.bind (run row27686Orientation.signs 20 0x61a5213032102173a62191402130321061a5a273217382a140312130321043a787a32173a3714371))).map Grid.toRows)
private def box27686_18_gram551_run0 : Option (Grid 12) := box27686_18_gram551_run0Rows.map Grid.ofRows
private theorem box27686_18_gram551_run0_eq : (box27686_18_gram547_right.bind (run row27686Orientation.signs 20 0x61a5213032102173a62191402130321061a5a273217382a140312130321043a787a32173a3714371)) = box27686_18_gram551_run0 := by decide +kernel

private theorem box27686_18_gram551_run : box27686_18_gram547_right.bind (run row27686Orientation.signs 20 0x61a5213032102173a62191402130321061a5a273217382a140312130321043a787a32173a3714371) = box27686_18_gram551_run0 :=
  box27686_18_gram551_run0_eq

private def box27686_18_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram551_run0 0 0 1 7 (-59187198090955) false).map Grid.toRows)
private def box27686_18_gram551_left : Option (Grid 12) := box27686_18_gram551_leftRows.map Grid.ofRows
private theorem box27686_18_gram551_left_eq : splitChild? row27686Orientation.signs box27686_18_gram551_run0 0 0 1 7 (-59187198090955) false = box27686_18_gram551_left := by decide +kernel

private def box27686_18_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram551_run0 0 0 1 7 (-59187198090955) true).map Grid.toRows)
private def box27686_18_gram551_right : Option (Grid 12) := box27686_18_gram551_rightRows.map Grid.ofRows
private theorem box27686_18_gram551_right_eq : splitChild? row27686Orientation.signs box27686_18_gram551_run0 0 0 1 7 (-59187198090955) true = box27686_18_gram551_right := by decide +kernel

private def box27686_18_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram551_left.bind (run row27686Orientation.signs 32 0x849398b696719731763286216321914061a590a38273985395435471a05150314031a621a94087a38573a273a0735073914375a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_18_gram552_run0 : Option (Grid 12) := box27686_18_gram552_run0Rows.map Grid.ofRows
private theorem box27686_18_gram552_run0_eq : (box27686_18_gram551_left.bind (run row27686Orientation.signs 32 0x849398b696719731763286216321914061a590a38273985395435471a05150314031a621a94087a38573a273a0735073914375a1a471a3715371437170317621)) = box27686_18_gram552_run0 := by decide +kernel

private theorem box27686_18_gram552_run : box27686_18_gram551_left.bind (run row27686Orientation.signs 32 0x849398b696719731763286216321914061a590a38273985395435471a05150314031a621a94087a38573a273a0735073914375a1a471a3715371437170317621) = box27686_18_gram552_run0 :=
  box27686_18_gram552_run0_eq

private def box27686_18_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram552_run0 0 0 1 10 (138509977801409) false).map Grid.toRows)
private def box27686_18_gram552_left : Option (Grid 12) := box27686_18_gram552_leftRows.map Grid.ofRows
private theorem box27686_18_gram552_left_eq : splitChild? row27686Orientation.signs box27686_18_gram552_run0 0 0 1 10 (138509977801409) false = box27686_18_gram552_left := by decide +kernel

private def box27686_18_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram552_run0 0 0 1 10 (138509977801409) true).map Grid.toRows)
private def box27686_18_gram552_right : Option (Grid 12) := box27686_18_gram552_rightRows.map Grid.ofRows
private theorem box27686_18_gram552_right_eq : splitChild? row27686Orientation.signs box27686_18_gram552_run0 0 0 1 10 (138509977801409) true = box27686_18_gram552_right := by decide +kernel

private def box27686_18_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram552_left.bind (run row27686Orientation.signs 32 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073507376329671847154715371a051705197419731a62186216321a9409840914084a761a587a390a380a3a983a2738073507387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_18_gram553_run0 : Option (Grid 12) := box27686_18_gram553_run0Rows.map Grid.ofRows
private theorem box27686_18_gram553_run0_eq : (box27686_18_gram552_left.bind (run row27686Orientation.signs 32 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073507376329671847154715371a051705197419731a62186216321a9409840914084a761a587a390a380a3a983a2738073507387a175a182a1a471a371a051a621)) = box27686_18_gram553_run0 := by decide +kernel

private def box27686_18_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram553_run0.bind (run row27686Orientation.signs 28 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073))).map Grid.toRows)
private def box27686_18_gram553_run32 : Option (Grid 12) := box27686_18_gram553_run32Rows.map Grid.ofRows
private theorem box27686_18_gram553_run32_eq : (box27686_18_gram553_run0.bind (run row27686Orientation.signs 28 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073)) = box27686_18_gram553_run32 := by decide +kernel

private theorem box27686_18_gram553_run : box27686_18_gram552_left.bind (run row27686Orientation.signs 60 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073507376329671847154715371a051705197419731a62186216321a9409840914084a761a587a390a380a3a983a2738073507387a175a182a1a471a371a051a621) = box27686_18_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073507376329671847154715371a051705197419731a62186216321a9409840914084a761a587a390a380a3a983a2738073507387a175a182a1a471a371a051a621 box27686_18_gram553_run0_eq (box27686_18_gram553_run32_eq)

def box27686_18_gram553 : Tree 12 := .close 60 0x96b898b696a5a693a983a3829562635296718261974197318621a94098409540914086b998b661a592a390a38493a9838273527381738073507376329671847154715371a051705197419731a62186216321a9409840914084a761a587a390a380a3a983a2738073507387a175a182a1a471a371a051a621
private theorem box27686_18_gram553_checked : box27686_18_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram553_run (by decide +kernel)

private def box27686_18_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram552_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a6938493827380739143607263526052967184715371a0517051974197314031a6218621a9409840914084a743a761a587a375a390a352738073507387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram554_run0 : Option (Grid 12) := box27686_18_gram554_run0Rows.map Grid.ofRows
private theorem box27686_18_gram554_run0_eq : (box27686_18_gram552_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a6938493827380739143607263526052967184715371a0517051974197314031a6218621a9409840914084a743a761a587a375a390a352738073507387a175a182a1a471a371a051)) = box27686_18_gram554_run0 := by decide +kernel

private def box27686_18_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram554_run0.bind (run row27686Orientation.signs 18 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a693849382738073))).map Grid.toRows)
private def box27686_18_gram554_run32 : Option (Grid 12) := box27686_18_gram554_run32Rows.map Grid.ofRows
private theorem box27686_18_gram554_run32_eq : (box27686_18_gram554_run0.bind (run row27686Orientation.signs 18 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a693849382738073)) = box27686_18_gram554_run32 := by decide +kernel

private theorem box27686_18_gram554_run : box27686_18_gram552_right.bind (run row27686Orientation.signs 50 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a6938493827380739143607263526052967184715371a0517051974197314031a6218621a9409840914084a743a761a587a375a390a352738073507387a175a182a1a471a371a051) = box27686_18_gram554_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a6938493827380739143607263526052967184715371a0517051974197314031a6218621a9409840914084a743a761a587a375a390a352738073507387a175a182a1a471a371a051 box27686_18_gram554_run0_eq (box27686_18_gram554_run32_eq)

def box27686_18_gram554 : Tree 12 := .close 50 0x63a996b863b8b39898b686216321a9409840961086b998b661a590a3a6938493827380739143607263526052967184715371a0517051974197314031a6218621a9409840914084a743a761a587a375a390a352738073507387a175a182a1a471a371a051
private theorem box27686_18_gram554_checked : box27686_18_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram554_run (by decide +kernel)

def box27686_18_gram552 : Tree 12 := .split 32 0x849398b696719731763286216321914061a590a38273985395435471a05150314031a621a94087a38573a273a0735073914375a1a471a3715371437170317621 1 10 (138509977801409) box27686_18_gram553 box27686_18_gram554
private theorem box27686_18_gram552_checked : box27686_18_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram552_run box27686_18_gram552_left_eq box27686_18_gram552_right_eq box27686_18_gram553_checked box27686_18_gram554_checked

private def box27686_18_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram551_right.bind (run row27686Orientation.signs 32 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671647154715371974197314031a62186217621a9402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621))).map Grid.toRows)
private def box27686_18_gram555_run0 : Option (Grid 12) := box27686_18_gram555_run0Rows.map Grid.ofRows
private theorem box27686_18_gram555_run0_eq : (box27686_18_gram551_right.bind (run row27686Orientation.signs 32 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671647154715371974197314031a62186217621a9402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621)) = box27686_18_gram555_run0 := by decide +kernel

private def box27686_18_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram555_run0.bind (run row27686Orientation.signs 32 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671))).map Grid.toRows)
private def box27686_18_gram555_run32 : Option (Grid 12) := box27686_18_gram555_run32Rows.map Grid.ofRows
private theorem box27686_18_gram555_run32_eq : (box27686_18_gram555_run0.bind (run row27686Orientation.signs 32 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671)) = box27686_18_gram555_run32 := by decide +kernel

private def box27686_18_gram555_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram555_run32.bind (run row27686Orientation.signs 31 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a27382735273217398539543))).map Grid.toRows)
private def box27686_18_gram555_run64 : Option (Grid 12) := box27686_18_gram555_run64Rows.map Grid.ofRows
private theorem box27686_18_gram555_run64_eq : (box27686_18_gram555_run32.bind (run row27686Orientation.signs 31 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a27382735273217398539543)) = box27686_18_gram555_run64 := by decide +kernel

private theorem box27686_18_gram555_run : box27686_18_gram551_right.bind (run row27686Orientation.signs 95 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671647154715371974197314031a62186217621a9402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621) = box27686_18_gram555_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671647154715371974197314031a62186217621a9402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621 box27686_18_gram555_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671 box27686_18_gram555_run32_eq (box27686_18_gram555_run64_eq))

def box27686_18_gram555 : Tree 12 := .close 95 0x63b8b3766375b794639475a3b7839753a38295626471826186217621649096402130321086b9b39898b661a592a390a36493a273827352732173985395436372607282a19671647154719731a621862176216021a94091402130321086b998b661a56475637575a390a38573a2738273217398539543914364a182a19671647154715371974197314031a62186217621a9402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621
private theorem box27686_18_gram555_checked : box27686_18_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram555_run (by decide +kernel)

def box27686_18_gram551 : Tree 12 := .split 20 0x61a5213032102173a62191402130321061a5a273217382a140312130321043a787a32173a3714371 1 7 (-59187198090955) box27686_18_gram552 box27686_18_gram555
private theorem box27686_18_gram551_checked : box27686_18_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram547_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram551_run box27686_18_gram551_left_eq box27686_18_gram551_right_eq box27686_18_gram552_checked box27686_18_gram555_checked

def box27686_18_gram547 : Tree 12 := .split 4 0x7653a95375a1a471 3 7 (4846927394696) box27686_18_gram548 box27686_18_gram551
private theorem box27686_18_gram547_checked : box27686_18_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram547_run box27686_18_gram547_left_eq box27686_18_gram547_right_eq box27686_18_gram548_checked box27686_18_gram551_checked

def box27686_18_gram539 : Tree 12 := .split 10 0xa6536352527353719541637275a1547192303210 1 10 (130775807053654) box27686_18_gram540 box27686_18_gram547
private theorem box27686_18_gram539_checked : box27686_18_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram538_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram539_run box27686_18_gram539_left_eq box27686_18_gram539_right_eq box27686_18_gram540_checked box27686_18_gram547_checked

private def box27686_18_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram538_right.bind (run row27686Orientation.signs 32 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a321736152605276327132a371537173216321502121307120321075a3527321737653637287a175a1a37153713271703121303210))).map Grid.toRows)
private def box27686_18_gram556_run0 : Option (Grid 12) := box27686_18_gram556_run0Rows.map Grid.ofRows
private theorem box27686_18_gram556_run0_eq : (box27686_18_gram538_right.bind (run row27686Orientation.signs 32 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a321736152605276327132a371537173216321502121307120321075a3527321737653637287a175a1a37153713271703121303210)) = box27686_18_gram556_run0 := by decide +kernel

private def box27686_18_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram556_run0.bind (run row27686Orientation.signs 32 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a3715371437142719731423176217321))).map Grid.toRows)
private def box27686_18_gram556_run32 : Option (Grid 12) := box27686_18_gram556_run32Rows.map Grid.ofRows
private theorem box27686_18_gram556_run32_eq : (box27686_18_gram556_run0.bind (run row27686Orientation.signs 32 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a3715371437142719731423176217321)) = box27686_18_gram556_run32 := by decide +kernel

private def box27686_18_gram556_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram556_run32.bind (run row27686Orientation.signs 10 0x51626132321063b996b8b39898b6527321739853))).map Grid.toRows)
private def box27686_18_gram556_run64 : Option (Grid 12) := box27686_18_gram556_run64Rows.map Grid.ofRows
private theorem box27686_18_gram556_run64_eq : (box27686_18_gram556_run32.bind (run row27686Orientation.signs 10 0x51626132321063b996b8b39898b6527321739853)) = box27686_18_gram556_run64 := by decide +kernel

private theorem box27686_18_gram556_run : box27686_18_gram538_right.bind (run row27686Orientation.signs 74 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a321736152605276327132a371537173216321502121307120321075a3527321737653637287a175a1a37153713271703121303210) = box27686_18_gram556_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a321736152605276327132a371537173216321502121307120321075a3527321737653637287a175a1a37153713271703121303210 box27686_18_gram556_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a3715371437142719731423176217321 box27686_18_gram556_run32_eq (box27686_18_gram556_run64_eq))

def box27686_18_gram556 : Tree 12 := .close 74 0x51626132321063b996b8b39898b65273217398539643954363728671647154715371437176216421732163212130961032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a321736152605276327132a371537173216321502121307120321075a3527321737653637287a175a1a37153713271703121303210
private theorem box27686_18_gram556_checked : box27686_18_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram538_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram556_run (by decide +kernel)

def box27686_18_gram538 : Tree 12 := .split 18 0x43a72173713275a1a3712130321021732130321021732130321021732130321021733210 1 7 (-49061959971880) box27686_18_gram539 box27686_18_gram556
theorem box27686_18_gram538_checked : box27686_18_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram528_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram538_run box27686_18_gram538_left_eq box27686_18_gram538_right_eq box27686_18_gram539_checked box27686_18_gram556_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
