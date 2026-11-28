module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram537_run : box27686_6_gram536_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram536_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram536_left

private def box27686_6_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram536_left 0 0 1 7 (-40359845613659) false).map Grid.toRows)
private def box27686_6_gram537_left : Option (Grid 12) := box27686_6_gram537_leftRows.map Grid.ofRows
private theorem box27686_6_gram537_left_eq : splitChild? row27686Orientation.signs box27686_6_gram536_left 0 0 1 7 (-40359845613659) false = box27686_6_gram537_left := by decide +kernel

private def box27686_6_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram536_left 0 0 1 7 (-40359845613659) true).map Grid.toRows)
private def box27686_6_gram537_right : Option (Grid 12) := box27686_6_gram537_rightRows.map Grid.ofRows
private theorem box27686_6_gram537_right_eq : splitChild? row27686Orientation.signs box27686_6_gram536_left 0 0 1 7 (-40359845613659) true = box27686_6_gram537_right := by decide +kernel

private def box27686_6_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram537_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram538_run0 : Option (Grid 12) := box27686_6_gram538_run0Rows.map Grid.ofRows
private theorem box27686_6_gram538_run0_eq : (box27686_6_gram537_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram538_run0 := by decide +kernel

private theorem box27686_6_gram538_run : box27686_6_gram537_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram538_run0 :=
  box27686_6_gram538_run0_eq

private def box27686_6_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram538_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram538_left : Option (Grid 12) := box27686_6_gram538_leftRows.map Grid.ofRows
private theorem box27686_6_gram538_left_eq : splitChild? row27686Orientation.signs box27686_6_gram538_run0 0 0 1 10 (87423006527693) false = box27686_6_gram538_left := by decide +kernel

private def box27686_6_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram538_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram538_right : Option (Grid 12) := box27686_6_gram538_rightRows.map Grid.ofRows
private theorem box27686_6_gram538_right_eq : splitChild? row27686Orientation.signs box27686_6_gram538_run0 0 0 1 10 (87423006527693) true = box27686_6_gram538_right := by decide +kernel

private def box27686_6_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram538_left.bind (run row27686Orientation.signs 32 0x87a1879197819731918071849174819397839173807387a184a1879180919871973190319174819397839871973184909180981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram539_run0 : Option (Grid 12) := box27686_6_gram539_run0Rows.map Grid.ofRows
private theorem box27686_6_gram539_run0_eq : (box27686_6_gram538_left.bind (run row27686Orientation.signs 32 0x87a1879197819731918071849174819397839173807387a184a1879180919871973190319174819397839871973184909180981091749783984084a7807387a1a471)) = box27686_6_gram539_run0 := by decide +kernel

private def box27686_6_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram539_run0.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_6_gram539_run32 : Option (Grid 12) := box27686_6_gram539_run32Rows.map Grid.ofRows
private theorem box27686_6_gram539_run32_eq : (box27686_6_gram539_run0.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_6_gram539_run32 := by decide +kernel

private theorem box27686_6_gram539_run : box27686_6_gram538_left.bind (run row27686Orientation.signs 33 0x87a1879197819731918071849174819397839173807387a184a1879180919871973190319174819397839871973184909180981091749783984084a7807387a1a471) = box27686_6_gram539_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87a1879197819731918071849174819397839173807387a184a1879180919871973190319174819397839871973184909180981091749783984084a7807387a1a471 box27686_6_gram539_run0_eq (box27686_6_gram539_run32_eq)

def box27686_6_gram539 : Tree 12 := .close 33 0x87a1879197819731918071849174819397839173807387a184a1879180919871973190319174819397839871973184909180981091749783984084a7807387a1a471
private theorem box27686_6_gram539_checked : box27686_6_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram538_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram539_run (by decide +kernel)

private def box27686_6_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram538_right.bind (run row27686Orientation.signs 14 0x9174978398408493403198308473807387a1437143a787a3a471a371))).map Grid.toRows)
private def box27686_6_gram540_run0 : Option (Grid 12) := box27686_6_gram540_run0Rows.map Grid.ofRows
private theorem box27686_6_gram540_run0_eq : (box27686_6_gram538_right.bind (run row27686Orientation.signs 14 0x9174978398408493403198308473807387a1437143a787a3a471a371)) = box27686_6_gram540_run0 := by decide +kernel

private theorem box27686_6_gram540_run : box27686_6_gram538_right.bind (run row27686Orientation.signs 14 0x9174978398408493403198308473807387a1437143a787a3a471a371) = box27686_6_gram540_run0 :=
  box27686_6_gram540_run0_eq

private def box27686_6_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram540_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram540_left : Option (Grid 12) := box27686_6_gram540_leftRows.map Grid.ofRows
private theorem box27686_6_gram540_left_eq : splitChild? row27686Orientation.signs box27686_6_gram540_run0 0 0 3 7 (72239506832321) false = box27686_6_gram540_left := by decide +kernel

private def box27686_6_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram540_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram540_right : Option (Grid 12) := box27686_6_gram540_rightRows.map Grid.ofRows
private theorem box27686_6_gram540_right_eq : splitChild? row27686Orientation.signs box27686_6_gram540_run0 0 0 3 7 (72239506832321) true = box27686_6_gram540_right := by decide +kernel

private def box27686_6_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram540_left.bind (run row27686Orientation.signs 32 0x71949784917387a197818471849081909810718491749783807387a140818471874190317031849071948193917380919031981091749783807387a18193917398109174978398408473807343717031))).map Grid.toRows)
private def box27686_6_gram541_run0 : Option (Grid 12) := box27686_6_gram541_run0Rows.map Grid.ofRows
private theorem box27686_6_gram541_run0_eq : (box27686_6_gram540_left.bind (run row27686Orientation.signs 32 0x71949784917387a197818471849081909810718491749783807387a140818471874190317031849071948193917380919031981091749783807387a18193917398109174978398408473807343717031)) = box27686_6_gram541_run0 := by decide +kernel

private def box27686_6_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram541_run0.bind (run row27686Orientation.signs 8 0x71949784917387a19781847184908190))).map Grid.toRows)
private def box27686_6_gram541_run32 : Option (Grid 12) := box27686_6_gram541_run32Rows.map Grid.ofRows
private theorem box27686_6_gram541_run32_eq : (box27686_6_gram541_run0.bind (run row27686Orientation.signs 8 0x71949784917387a19781847184908190)) = box27686_6_gram541_run32 := by decide +kernel

private theorem box27686_6_gram541_run : box27686_6_gram540_left.bind (run row27686Orientation.signs 40 0x71949784917387a197818471849081909810718491749783807387a140818471874190317031849071948193917380919031981091749783807387a18193917398109174978398408473807343717031) = box27686_6_gram541_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x71949784917387a197818471849081909810718491749783807387a140818471874190317031849071948193917380919031981091749783807387a18193917398109174978398408473807343717031 box27686_6_gram541_run0_eq (box27686_6_gram541_run32_eq)

def box27686_6_gram541 : Tree 12 := .close 40 0x71949784917387a197818471849081909810718491749783807387a140818471874190317031849071948193917380919031981091749783807387a18193917398109174978398408473807343717031
private theorem box27686_6_gram541_checked : box27686_6_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram540_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram541_run (by decide +kernel)

private def box27686_6_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram540_right.bind (run row27686Orientation.signs 32 0x8174817387a1874184908193719397839173807387a140819871847187419731903184909174819397839173807387a184a0981091748193978391734031981091749783a0738073a0729871a371437197317031))).map Grid.toRows)
private def box27686_6_gram542_run0 : Option (Grid 12) := box27686_6_gram542_run0Rows.map Grid.ofRows
private theorem box27686_6_gram542_run0_eq : (box27686_6_gram540_right.bind (run row27686Orientation.signs 32 0x8174817387a1874184908193719397839173807387a140819871847187419731903184909174819397839173807387a184a0981091748193978391734031981091749783a0738073a0729871a371437197317031)) = box27686_6_gram542_run0 := by decide +kernel

private def box27686_6_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram542_run0.bind (run row27686Orientation.signs 10 0x8174817387a18741849081937193978391738073))).map Grid.toRows)
private def box27686_6_gram542_run32 : Option (Grid 12) := box27686_6_gram542_run32Rows.map Grid.ofRows
private theorem box27686_6_gram542_run32_eq : (box27686_6_gram542_run0.bind (run row27686Orientation.signs 10 0x8174817387a18741849081937193978391738073)) = box27686_6_gram542_run32 := by decide +kernel

private theorem box27686_6_gram542_run : box27686_6_gram540_right.bind (run row27686Orientation.signs 42 0x8174817387a1874184908193719397839173807387a140819871847187419731903184909174819397839173807387a184a0981091748193978391734031981091749783a0738073a0729871a371437197317031) = box27686_6_gram542_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8174817387a1874184908193719397839173807387a140819871847187419731903184909174819397839173807387a184a0981091748193978391734031981091749783a0738073a0729871a371437197317031 box27686_6_gram542_run0_eq (box27686_6_gram542_run32_eq)

def box27686_6_gram542 : Tree 12 := .close 42 0x8174817387a1874184908193719397839173807387a140819871847187419731903184909174819397839173807387a184a0981091748193978391734031981091749783a0738073a0729871a371437197317031
private theorem box27686_6_gram542_checked : box27686_6_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram540_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram542_run (by decide +kernel)

def box27686_6_gram540 : Tree 12 := .split 14 0x9174978398408493403198308473807387a1437143a787a3a471a371 3 7 (72239506832321) box27686_6_gram541 box27686_6_gram542
private theorem box27686_6_gram540_checked : box27686_6_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram538_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram540_run box27686_6_gram540_left_eq box27686_6_gram540_right_eq box27686_6_gram541_checked box27686_6_gram542_checked

def box27686_6_gram538 : Tree 12 := .split 2 0x84717031 1 10 (87423006527693) box27686_6_gram539 box27686_6_gram540
private theorem box27686_6_gram538_checked : box27686_6_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram537_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram538_run box27686_6_gram538_left_eq box27686_6_gram538_right_eq box27686_6_gram539_checked box27686_6_gram540_checked

private def box27686_6_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram537_right.bind (run row27686Orientation.signs 10 0x9230213032102130321021733270a273a3717031))).map Grid.toRows)
private def box27686_6_gram543_run0 : Option (Grid 12) := box27686_6_gram543_run0Rows.map Grid.ofRows
private theorem box27686_6_gram543_run0_eq : (box27686_6_gram537_right.bind (run row27686Orientation.signs 10 0x9230213032102130321021733270a273a3717031)) = box27686_6_gram543_run0 := by decide +kernel

private theorem box27686_6_gram543_run : box27686_6_gram537_right.bind (run row27686Orientation.signs 10 0x9230213032102130321021733270a273a3717031) = box27686_6_gram543_run0 :=
  box27686_6_gram543_run0_eq

private def box27686_6_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram543_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram543_left : Option (Grid 12) := box27686_6_gram543_leftRows.map Grid.ofRows
private theorem box27686_6_gram543_left_eq : splitChild? row27686Orientation.signs box27686_6_gram543_run0 0 0 1 10 (87423006527693) false = box27686_6_gram543_left := by decide +kernel

private def box27686_6_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram543_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram543_right : Option (Grid 12) := box27686_6_gram543_rightRows.map Grid.ofRows
private theorem box27686_6_gram543_right_eq : splitChild? row27686Orientation.signs box27686_6_gram543_run0 0 0 1 10 (87423006527693) true = box27686_6_gram543_right := by decide +kernel

private def box27686_6_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram543_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram544_run0 : Option (Grid 12) := box27686_6_gram544_run0Rows.map Grid.ofRows
private theorem box27686_6_gram544_run0_eq : (box27686_6_gram543_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram544_run0 := by decide +kernel

private theorem box27686_6_gram544_run : box27686_6_gram543_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram544_run0 :=
  box27686_6_gram544_run0_eq

private def box27686_6_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram544_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram544_left : Option (Grid 12) := box27686_6_gram544_leftRows.map Grid.ofRows
private theorem box27686_6_gram544_left_eq : splitChild? row27686Orientation.signs box27686_6_gram544_run0 0 0 3 7 (72239506832321) false = box27686_6_gram544_left := by decide +kernel

private def box27686_6_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram544_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram544_right : Option (Grid 12) := box27686_6_gram544_rightRows.map Grid.ofRows
private theorem box27686_6_gram544_right_eq : splitChild? row27686Orientation.signs box27686_6_gram544_run0 0 0 3 7 (72239506832321) true = box27686_6_gram544_right := by decide +kernel

private def box27686_6_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram544_left.bind (run row27686Orientation.signs 13 0x9830321081738073703287a121303210817387a1213032102173))).map Grid.toRows)
private def box27686_6_gram545_run0 : Option (Grid 12) := box27686_6_gram545_run0Rows.map Grid.ofRows
private theorem box27686_6_gram545_run0_eq : (box27686_6_gram544_left.bind (run row27686Orientation.signs 13 0x9830321081738073703287a121303210817387a1213032102173)) = box27686_6_gram545_run0 := by decide +kernel

private theorem box27686_6_gram545_run : box27686_6_gram544_left.bind (run row27686Orientation.signs 13 0x9830321081738073703287a121303210817387a1213032102173) = box27686_6_gram545_run0 :=
  box27686_6_gram545_run0_eq

private def box27686_6_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram545_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram545_left : Option (Grid 12) := box27686_6_gram545_leftRows.map Grid.ofRows
private theorem box27686_6_gram545_left_eq : splitChild? row27686Orientation.signs box27686_6_gram545_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram545_left := by decide +kernel

private def box27686_6_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram545_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram545_right : Option (Grid 12) := box27686_6_gram545_rightRows.map Grid.ofRows
private theorem box27686_6_gram545_right_eq : splitChild? row27686Orientation.signs box27686_6_gram545_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram545_right := by decide +kernel

private def box27686_6_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram545_left.bind (run row27686Orientation.signs 32 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a59874917484938193a983978385735273a653635284a1987185715371437197319180632084a743a791749783827352738073607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_6_gram546_run0 : Option (Grid 12) := box27686_6_gram546_run0Rows.map Grid.ofRows
private theorem box27686_6_gram546_run0_eq : (box27686_6_gram545_left.bind (run row27686Orientation.signs 32 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a59874917484938193a983978385735273a653635284a1987185715371437197319180632084a743a791749783827352738073607287a175a1a471a37153717031)) = box27686_6_gram546_run0 := by decide +kernel

private def box27686_6_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram546_run0.bind (run row27686Orientation.signs 16 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a5))).map Grid.toRows)
private def box27686_6_gram546_run32 : Option (Grid 12) := box27686_6_gram546_run32Rows.map Grid.ofRows
private theorem box27686_6_gram546_run32_eq : (box27686_6_gram546_run0.bind (run row27686Orientation.signs 16 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a5)) = box27686_6_gram546_run32 := by decide +kernel

private theorem box27686_6_gram546_run : box27686_6_gram545_left.bind (run row27686Orientation.signs 48 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a59874917484938193a983978385735273a653635284a1987185715371437197319180632084a743a791749783827352738073607287a175a1a471a37153717031) = box27686_6_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a59874917484938193a983978385735273a653635284a1987185715371437197319180632084a743a791749783827352738073607287a175a1a471a37153717031 box27686_6_gram546_run0_eq (box27686_6_gram546_run32_eq)

def box27686_6_gram546 : Tree 12 := .close 48 0x409898b696a5a9749573a653635298719571847197314031862196b886a561a59874917484938193a983978385735273a653635284a1987185715371437197319180632084a743a791749783827352738073607287a175a1a471a37153717031
private theorem box27686_6_gram546_checked : box27686_6_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram546_run (by decide +kernel)

private def box27686_6_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram545_right.bind (run row27686Orientation.signs 32 0x8265827352638562867176212130321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607287a175a1a3715371))).map Grid.toRows)
private def box27686_6_gram547_run0 : Option (Grid 12) := box27686_6_gram547_run0Rows.map Grid.ofRows
private theorem box27686_6_gram547_run0_eq : (box27686_6_gram545_right.bind (run row27686Orientation.signs 32 0x8265827352638562867176212130321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607287a175a1a3715371)) = box27686_6_gram547_run0 := by decide +kernel

private def box27686_6_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram547_run0.bind (run row27686Orientation.signs 3 0x826582735263))).map Grid.toRows)
private def box27686_6_gram547_run32 : Option (Grid 12) := box27686_6_gram547_run32Rows.map Grid.ofRows
private theorem box27686_6_gram547_run32_eq : (box27686_6_gram547_run0.bind (run row27686Orientation.signs 3 0x826582735263)) = box27686_6_gram547_run32 := by decide +kernel

private theorem box27686_6_gram547_run : box27686_6_gram545_right.bind (run row27686Orientation.signs 35 0x8265827352638562867176212130321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607287a175a1a3715371) = box27686_6_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8265827352638562867176212130321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607287a175a1a3715371 box27686_6_gram547_run0_eq (box27686_6_gram547_run32_eq)

def box27686_6_gram547 : Tree 12 := .close 35 0x8265827352638562867176212130321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607287a175a1a3715371
private theorem box27686_6_gram547_checked : box27686_6_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram547_run (by decide +kernel)

def box27686_6_gram545 : Tree 12 := .split 13 0x9830321081738073703287a121303210817387a1213032102173 1 7 (-28594055385151) box27686_6_gram546 box27686_6_gram547
private theorem box27686_6_gram545_checked : box27686_6_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram544_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram545_run box27686_6_gram545_left_eq box27686_6_gram545_right_eq box27686_6_gram546_checked box27686_6_gram547_checked

private def box27686_6_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram544_right.bind (run row27686Orientation.signs 14 0x60722130321081737653213063203210607287a12130321021737031))).map Grid.toRows)
private def box27686_6_gram548_run0 : Option (Grid 12) := box27686_6_gram548_run0Rows.map Grid.ofRows
private theorem box27686_6_gram548_run0_eq : (box27686_6_gram544_right.bind (run row27686Orientation.signs 14 0x60722130321081737653213063203210607287a12130321021737031)) = box27686_6_gram548_run0 := by decide +kernel

private theorem box27686_6_gram548_run : box27686_6_gram544_right.bind (run row27686Orientation.signs 14 0x60722130321081737653213063203210607287a12130321021737031) = box27686_6_gram548_run0 :=
  box27686_6_gram548_run0_eq

private def box27686_6_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram548_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram548_left : Option (Grid 12) := box27686_6_gram548_leftRows.map Grid.ofRows
private theorem box27686_6_gram548_left_eq : splitChild? row27686Orientation.signs box27686_6_gram548_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram548_left := by decide +kernel

private def box27686_6_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram548_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram548_right : Option (Grid 12) := box27686_6_gram548_rightRows.map Grid.ofRows
private theorem box27686_6_gram548_right_eq : splitChild? row27686Orientation.signs box27686_6_gram548_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram548_right := by decide +kernel

private def box27686_6_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram548_left.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a0818471874190314031849091809840b39891748193a9839783a2739843914384a14371403184a0849091803270983043a784a5a073807387a18571a4715471a37143717031))).map Grid.toRows)
private def box27686_6_gram549_run0 : Option (Grid 12) := box27686_6_gram549_run0Rows.map Grid.ofRows
private theorem box27686_6_gram549_run0_eq : (box27686_6_gram548_left.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a0818471874190314031849091809840b39891748193a9839783a2739843914384a14371403184a0849091803270983043a784a5a073807387a18571a4715471a37143717031)) = box27686_6_gram549_run0 := by decide +kernel

private def box27686_6_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram549_run0.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a08184718741))).map Grid.toRows)
private def box27686_6_gram549_run32 : Option (Grid 12) := box27686_6_gram549_run32Rows.map Grid.ofRows
private theorem box27686_6_gram549_run32_eq : (box27686_6_gram549_run0.bind (run row27686Orientation.signs 32 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a08184718741)) = box27686_6_gram549_run32 := by decide +kernel

private def box27686_6_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram549_run32.bind (run row27686Orientation.signs 16 0x70b2b072b781b281b08170818271874184909840b198b098b297b19771949874))).map Grid.toRows)
private def box27686_6_gram549_run64 : Option (Grid 12) := box27686_6_gram549_run64Rows.map Grid.ofRows
private theorem box27686_6_gram549_run64_eq : (box27686_6_gram549_run32.bind (run row27686Orientation.signs 16 0x70b2b072b781b281b08170818271874184909840b198b098b297b19771949874)) = box27686_6_gram549_run64 := by decide +kernel

private theorem box27686_6_gram549_run : box27686_6_gram548_left.bind (run row27686Orientation.signs 80 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a0818471874190314031849091809840b39891748193a9839783a2739843914384a14371403184a0849091803270983043a784a5a073807387a18571a4715471a37143717031) = box27686_6_gram549_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a0818471874190314031849091809840b39891748193a9839783a2739843914384a14371403184a0849091803270983043a784a5a073807387a18571a4715471a37143717031 box27686_6_gram549_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a08184718741 box27686_6_gram549_run32_eq (box27686_6_gram549_run64_eq))

def box27686_6_gram549 : Tree 12 := .close 80 0x70b2b072b781b281b08170818271874184909840b198b098b297b197719498749174819397839183b08382738173807387a1b7814081847187419731903192a084909840b794b184a9749174b1938193978391738173807387a1a0818471874190314031849091809840b39891748193a9839783a2739843914384a14371403184a0849091803270983043a784a5a073807387a18571a4715471a37143717031
private theorem box27686_6_gram549_checked : box27686_6_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram549_run (by decide +kernel)

private def box27686_6_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram548_right.bind (run row27686Orientation.signs 32 0x706276816081618761758173807376327621321063a861a5a685a62186212130321061a58571a271a621213086a561a585738273a6537653635287a163203210527360725371a2712130321081732173765387a175a1a371537170316320))).map Grid.toRows)
private def box27686_6_gram550_run0 : Option (Grid 12) := box27686_6_gram550_run0Rows.map Grid.ofRows
private theorem box27686_6_gram550_run0_eq : (box27686_6_gram548_right.bind (run row27686Orientation.signs 32 0x706276816081618761758173807376327621321063a861a5a685a62186212130321061a58571a271a621213086a561a585738273a6537653635287a163203210527360725371a2712130321081732173765387a175a1a371537170316320)) = box27686_6_gram550_run0 := by decide +kernel

private def box27686_6_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram550_run0.bind (run row27686Orientation.signs 15 0x706276816081618761758173807376327621321063a861a5a685a6218621))).map Grid.toRows)
private def box27686_6_gram550_run32 : Option (Grid 12) := box27686_6_gram550_run32Rows.map Grid.ofRows
private theorem box27686_6_gram550_run32_eq : (box27686_6_gram550_run0.bind (run row27686Orientation.signs 15 0x706276816081618761758173807376327621321063a861a5a685a6218621)) = box27686_6_gram550_run32 := by decide +kernel

private theorem box27686_6_gram550_run : box27686_6_gram548_right.bind (run row27686Orientation.signs 47 0x706276816081618761758173807376327621321063a861a5a685a62186212130321061a58571a271a621213086a561a585738273a6537653635287a163203210527360725371a2712130321081732173765387a175a1a371537170316320) = box27686_6_gram550_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x706276816081618761758173807376327621321063a861a5a685a62186212130321061a58571a271a621213086a561a585738273a6537653635287a163203210527360725371a2712130321081732173765387a175a1a371537170316320 box27686_6_gram550_run0_eq (box27686_6_gram550_run32_eq)

def box27686_6_gram550 : Tree 12 := .close 47 0x706276816081618761758173807376327621321063a861a5a685a62186212130321061a58571a271a621213086a561a585738273a6537653635287a163203210527360725371a2712130321081732173765387a175a1a371537170316320
private theorem box27686_6_gram550_checked : box27686_6_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram548_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram550_run (by decide +kernel)

def box27686_6_gram548 : Tree 12 := .split 14 0x60722130321081737653213063203210607287a12130321021737031 1 7 (-28594055385151) box27686_6_gram549 box27686_6_gram550
private theorem box27686_6_gram548_checked : box27686_6_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram548_run box27686_6_gram548_left_eq box27686_6_gram548_right_eq box27686_6_gram549_checked box27686_6_gram550_checked

def box27686_6_gram544 : Tree 12 := .split 1 0x75a1 3 7 (72239506832321) box27686_6_gram545 box27686_6_gram548
private theorem box27686_6_gram544_checked : box27686_6_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram544_run box27686_6_gram544_left_eq box27686_6_gram544_right_eq box27686_6_gram545_checked box27686_6_gram548_checked

private def box27686_6_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram543_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram551_run0 : Option (Grid 12) := box27686_6_gram551_run0Rows.map Grid.ofRows
private theorem box27686_6_gram551_run0_eq : (box27686_6_gram543_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram551_run0 := by decide +kernel

private theorem box27686_6_gram551_run : box27686_6_gram543_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram551_run0 :=
  box27686_6_gram551_run0_eq

private def box27686_6_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram551_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram551_left : Option (Grid 12) := box27686_6_gram551_leftRows.map Grid.ofRows
private theorem box27686_6_gram551_left_eq : splitChild? row27686Orientation.signs box27686_6_gram551_run0 0 0 3 7 (72239506832321) false = box27686_6_gram551_left := by decide +kernel

private def box27686_6_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram551_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram551_right : Option (Grid 12) := box27686_6_gram551_rightRows.map Grid.ofRows
private theorem box27686_6_gram551_right_eq : splitChild? row27686Orientation.signs box27686_6_gram551_run0 0 0 3 7 (72239506832321) true = box27686_6_gram551_right := by decide +kernel

private def box27686_6_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram551_left.bind (run row27686Orientation.signs 32 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1a62161a5a62161a5a62161a5a273a6537653635263203210527381736072703287a1213032107653637221303210765321306320321021736072a37153717031))).map Grid.toRows)
private def box27686_6_gram552_run0 : Option (Grid 12) := box27686_6_gram552_run0Rows.map Grid.ofRows
private theorem box27686_6_gram552_run0_eq : (box27686_6_gram551_left.bind (run row27686Orientation.signs 32 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1a62161a5a62161a5a62161a5a273a6537653635263203210527381736072703287a1213032107653637221303210765321306320321021736072a37153717031)) = box27686_6_gram552_run0 := by decide +kernel

private def box27686_6_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram552_run0.bind (run row27686Orientation.signs 18 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1))).map Grid.toRows)
private def box27686_6_gram552_run32 : Option (Grid 12) := box27686_6_gram552_run32Rows.map Grid.ofRows
private theorem box27686_6_gram552_run32_eq : (box27686_6_gram552_run0.bind (run row27686Orientation.signs 18 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1)) = box27686_6_gram552_run32 := by decide +kernel

private theorem box27686_6_gram552_run : box27686_6_gram551_left.bind (run row27686Orientation.signs 50 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1a62161a5a62161a5a62161a5a273a6537653635263203210527381736072703287a1213032107653637221303210765321306320321021736072a37153717031) = box27686_6_gram552_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1a62161a5a62161a5a62161a5a273a6537653635263203210527381736072703287a1213032107653637221303210765321306320321021736072a37153717031 box27686_6_gram552_run0_eq (box27686_6_gram552_run32_eq)

private def box27686_6_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram552_run32 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram552_left : Option (Grid 12) := box27686_6_gram552_leftRows.map Grid.ofRows
private theorem box27686_6_gram552_left_eq : splitChild? row27686Orientation.signs box27686_6_gram552_run32 0 0 1 7 (-28594055385151) false = box27686_6_gram552_left := by decide +kernel

private def box27686_6_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram552_run32 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram552_right : Option (Grid 12) := box27686_6_gram552_rightRows.map Grid.ofRows
private theorem box27686_6_gram552_right_eq : splitChild? row27686Orientation.signs box27686_6_gram552_run32 0 0 1 7 (-28594055385151) true = box27686_6_gram552_right := by decide +kernel

private def box27686_6_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram552_left.bind (run row27686Orientation.signs 29 0x608386738073876380637063637260727632768160818671637163a8a6856175857381738073873287a175a1a6718671a3715371826170317621))).map Grid.toRows)
private def box27686_6_gram553_run0 : Option (Grid 12) := box27686_6_gram553_run0Rows.map Grid.ofRows
private theorem box27686_6_gram553_run0_eq : (box27686_6_gram552_left.bind (run row27686Orientation.signs 29 0x608386738073876380637063637260727632768160818671637163a8a6856175857381738073873287a175a1a6718671a3715371826170317621)) = box27686_6_gram553_run0 := by decide +kernel

private theorem box27686_6_gram553_run : box27686_6_gram552_left.bind (run row27686Orientation.signs 29 0x608386738073876380637063637260727632768160818671637163a8a6856175857381738073873287a175a1a6718671a3715371826170317621) = box27686_6_gram553_run0 :=
  box27686_6_gram553_run0_eq

def box27686_6_gram553 : Tree 12 := .close 29 0x608386738073876380637063637260727632768160818671637163a8a6856175857381738073873287a175a1a6718671a3715371826170317621
private theorem box27686_6_gram553_checked : box27686_6_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram553_run (by decide +kernel)

private def box27686_6_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram552_right.bind (run row27686Orientation.signs 16 0x76327681321063a821866375617582738173217387a175a1a6718671a3717621))).map Grid.toRows)
private def box27686_6_gram554_run0 : Option (Grid 12) := box27686_6_gram554_run0Rows.map Grid.ofRows
private theorem box27686_6_gram554_run0_eq : (box27686_6_gram552_right.bind (run row27686Orientation.signs 16 0x76327681321063a821866375617582738173217387a175a1a6718671a3717621)) = box27686_6_gram554_run0 := by decide +kernel

private theorem box27686_6_gram554_run : box27686_6_gram552_right.bind (run row27686Orientation.signs 16 0x76327681321063a821866375617582738173217387a175a1a6718671a3717621) = box27686_6_gram554_run0 :=
  box27686_6_gram554_run0_eq

def box27686_6_gram554 : Tree 12 := .close 16 0x76327681321063a821866375617582738173217387a175a1a6718671a3717621
private theorem box27686_6_gram554_checked : box27686_6_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram554_run (by decide +kernel)

def box27686_6_gram552 : Tree 12 := .split 50 0x8173873287a1826181738732826161758273817387a1867176216175762161a5817387a1a62161a5a62161a5a62161a5a273a6537653635263203210527381736072703287a1213032107653637221303210765321306320321021736072a37153717031 1 7 (-28594055385151) box27686_6_gram553 box27686_6_gram554
private theorem box27686_6_gram552_checked : box27686_6_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram552_run box27686_6_gram552_left_eq box27686_6_gram552_right_eq box27686_6_gram553_checked box27686_6_gram554_checked

private def box27686_6_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram551_right.bind (run row27686Orientation.signs 4 0x817387a1817387a1))).map Grid.toRows)
private def box27686_6_gram555_run0 : Option (Grid 12) := box27686_6_gram555_run0Rows.map Grid.ofRows
private theorem box27686_6_gram555_run0_eq : (box27686_6_gram551_right.bind (run row27686Orientation.signs 4 0x817387a1817387a1)) = box27686_6_gram555_run0 := by decide +kernel

private theorem box27686_6_gram555_run : box27686_6_gram551_right.bind (run row27686Orientation.signs 4 0x817387a1817387a1) = box27686_6_gram555_run0 :=
  box27686_6_gram555_run0_eq

private def box27686_6_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram555_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram555_left : Option (Grid 12) := box27686_6_gram555_leftRows.map Grid.ofRows
private theorem box27686_6_gram555_left_eq : splitChild? row27686Orientation.signs box27686_6_gram555_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram555_left := by decide +kernel

private def box27686_6_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram555_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram555_right : Option (Grid 12) := box27686_6_gram555_rightRows.map Grid.ofRows
private theorem box27686_6_gram555_right_eq : splitChild? row27686Orientation.signs box27686_6_gram555_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram555_right := by decide +kernel

private def box27686_6_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram555_left.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a9839783607287a184a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram556_run0 : Option (Grid 12) := box27686_6_gram556_run0Rows.map Grid.ofRows
private theorem box27686_6_gram556_run0_eq : (box27686_6_gram555_left.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a9839783607287a184a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031)) = box27686_6_gram556_run0 := by decide +kernel

private def box27686_6_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram556_run0.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a98397836072))).map Grid.toRows)
private def box27686_6_gram556_run32 : Option (Grid 12) := box27686_6_gram556_run32Rows.map Grid.ofRows
private theorem box27686_6_gram556_run32_eq : (box27686_6_gram556_run0.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a98397836072)) = box27686_6_gram556_run32 := by decide +kernel

private def box27686_6_gram556_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram556_run32.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031))).map Grid.toRows)
private def box27686_6_gram556_run64 : Option (Grid 12) := box27686_6_gram556_run64Rows.map Grid.ofRows
private theorem box27686_6_gram556_run64_eq : (box27686_6_gram556_run32.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031)) = box27686_6_gram556_run64 := by decide +kernel

private def box27686_6_gram556_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram556_run64.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781))).map Grid.toRows)
private def box27686_6_gram556_run96 : Option (Grid 12) := box27686_6_gram556_run96Rows.map Grid.ofRows
private theorem box27686_6_gram556_run96_eq : (box27686_6_gram556_run64.bind (run row27686Orientation.signs 32 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781)) = box27686_6_gram556_run96 := by decide +kernel

private def box27686_6_gram556_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram556_run96.bind (run row27686Orientation.signs 18 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a18571))).map Grid.toRows)
private def box27686_6_gram556_run128 : Option (Grid 12) := box27686_6_gram556_run128Rows.map Grid.ofRows
private theorem box27686_6_gram556_run128_eq : (box27686_6_gram556_run96.bind (run row27686Orientation.signs 18 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a18571)) = box27686_6_gram556_run128 := by decide +kernel

private theorem box27686_6_gram556_run : box27686_6_gram555_left.bind (run row27686Orientation.signs 146 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a9839783607287a184a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031) = box27686_6_gram556_run128 :=
  run_from_eq row27686Orientation.signs 32 114 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a9839783607287a184a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031 box27686_6_gram556_run0_eq (run_from_eq row27686Orientation.signs 32 82 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a98397836072 box27686_6_gram556_run32_eq (run_from_eq row27686Orientation.signs 32 50 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031 box27686_6_gram556_run64_eq (run_from_eq row27686Orientation.signs 32 18 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781 box27686_6_gram556_run96_eq (box27686_6_gram556_run128_eq))))

private def box27686_6_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram556_run128 0 0 1 10 (99188796756201) false).map Grid.toRows)
private def box27686_6_gram556_left : Option (Grid 12) := box27686_6_gram556_leftRows.map Grid.ofRows
private theorem box27686_6_gram556_left_eq : splitChild? row27686Orientation.signs box27686_6_gram556_run128 0 0 1 10 (99188796756201) false = box27686_6_gram556_left := by decide +kernel

private def box27686_6_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram556_run128 0 0 1 10 (99188796756201) true).map Grid.toRows)
private def box27686_6_gram556_right : Option (Grid 12) := box27686_6_gram556_rightRows.map Grid.ofRows
private theorem box27686_6_gram556_right_eq : splitChild? row27686Orientation.signs box27686_6_gram556_run128 0 0 1 10 (99188796756201) true = box27686_6_gram556_right := by decide +kernel

private def box27686_6_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram556_left.bind (run row27686Orientation.signs 4 0xb1626152b2812180))).map Grid.toRows)
private def box27686_6_gram557_run0 : Option (Grid 12) := box27686_6_gram557_run0Rows.map Grid.ofRows
private theorem box27686_6_gram557_run0_eq : (box27686_6_gram556_left.bind (run row27686Orientation.signs 4 0xb1626152b2812180)) = box27686_6_gram557_run0 := by decide +kernel

private theorem box27686_6_gram557_run : box27686_6_gram556_left.bind (run row27686Orientation.signs 4 0xb1626152b2812180) = box27686_6_gram557_run0 :=
  box27686_6_gram557_run0_eq

def box27686_6_gram557 : Tree 12 := .close 4 0xb1626152b2812180
private theorem box27686_6_gram557_checked : box27686_6_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram556_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram557_run (by decide +kernel)

private def box27686_6_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram556_right.bind (run row27686Orientation.signs 4 0xb1626152b2812180))).map Grid.toRows)
private def box27686_6_gram558_run0 : Option (Grid 12) := box27686_6_gram558_run0Rows.map Grid.ofRows
private theorem box27686_6_gram558_run0_eq : (box27686_6_gram556_right.bind (run row27686Orientation.signs 4 0xb1626152b2812180)) = box27686_6_gram558_run0 := by decide +kernel

private theorem box27686_6_gram558_run : box27686_6_gram556_right.bind (run row27686Orientation.signs 4 0xb1626152b2812180) = box27686_6_gram558_run0 :=
  box27686_6_gram558_run0_eq

def box27686_6_gram558 : Tree 12 := .close 4 0xb1626152b2812180
private theorem box27686_6_gram558_checked : box27686_6_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram556_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram558_run (by decide +kernel)

def box27686_6_gram556 : Tree 12 := .split 146 0xb19882b652b686a5b265b184917481939783827391738073a653b253b562635287a1857184909840b398b597b29752b6917481939783917387a1b78195718471954185419731903192a084909840b198b597b297b1849174819397839173807387a1b781b4819571847195419731903192a084909840b198b184a974917481939783b1839173807387a18471903184909840b3989174819397839173807387a184719031849098409174819397839173807387a18471917481939783917387a184a1b794917481939783917387a191748193978387a19840632091748193a9839783607287a184a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031 1 10 (99188796756201) box27686_6_gram557 box27686_6_gram558
private theorem box27686_6_gram556_checked : box27686_6_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram555_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram556_run box27686_6_gram556_left_eq box27686_6_gram556_right_eq box27686_6_gram557_checked box27686_6_gram558_checked

private def box27686_6_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram555_right.bind (run row27686Orientation.signs 32 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a685617585738273817387a1a671867176212130321061a5a6212130321061a5a2738173a6537653635287a121306320321052738173607287a15371213032108173217375a1a3717651))).map Grid.toRows)
private def box27686_6_gram559_run0 : Option (Grid 12) := box27686_6_gram559_run0Rows.map Grid.ofRows
private theorem box27686_6_gram559_run0_eq : (box27686_6_gram555_right.bind (run row27686Orientation.signs 32 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a685617585738273817387a1a671867176212130321061a5a6212130321061a5a2738173a6537653635287a121306320321052738173607287a15371213032108173217375a1a3717651)) = box27686_6_gram559_run0 := by decide +kernel

private def box27686_6_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram559_run0.bind (run row27686Orientation.signs 20 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a6856175857382738173))).map Grid.toRows)
private def box27686_6_gram559_run32 : Option (Grid 12) := box27686_6_gram559_run32Rows.map Grid.ofRows
private theorem box27686_6_gram559_run32_eq : (box27686_6_gram559_run0.bind (run row27686Orientation.signs 20 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a6856175857382738173)) = box27686_6_gram559_run32 := by decide +kernel

private theorem box27686_6_gram559_run : box27686_6_gram555_right.bind (run row27686Orientation.signs 52 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a685617585738273817387a1a671867176212130321061a5a6212130321061a5a2738173a6537653635287a121306320321052738173607287a15371213032108173217375a1a3717651) = box27686_6_gram559_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a685617585738273817387a1a671867176212130321061a5a6212130321061a5a2738173a6537653635287a121306320321052738173607287a15371213032108173217375a1a3717651 box27686_6_gram559_run0_eq (box27686_6_gram559_run32_eq)

def box27686_6_gram559 : Tree 12 := .close 52 0xa1766175a6837683a67386738763a38261826372763276816371826163a8a685617585738273817387a1a671867176212130321061a5a6212130321061a5a2738173a6537653635287a121306320321052738173607287a15371213032108173217375a1a3717651
private theorem box27686_6_gram559_checked : box27686_6_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram559_run (by decide +kernel)

def box27686_6_gram555 : Tree 12 := .split 4 0x817387a1817387a1 1 7 (-28594055385151) box27686_6_gram556 box27686_6_gram559
private theorem box27686_6_gram555_checked : box27686_6_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram551_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram555_run box27686_6_gram555_left_eq box27686_6_gram555_right_eq box27686_6_gram556_checked box27686_6_gram559_checked

def box27686_6_gram551 : Tree 12 := .split 1 0x75a1 3 7 (72239506832321) box27686_6_gram552 box27686_6_gram555
private theorem box27686_6_gram551_checked : box27686_6_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram543_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram551_run box27686_6_gram551_left_eq box27686_6_gram551_right_eq box27686_6_gram552_checked box27686_6_gram555_checked

def box27686_6_gram543 : Tree 12 := .split 10 0x9230213032102130321021733270a273a3717031 1 10 (87423006527693) box27686_6_gram544 box27686_6_gram551
private theorem box27686_6_gram543_checked : box27686_6_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram537_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram543_run box27686_6_gram543_left_eq box27686_6_gram543_right_eq box27686_6_gram544_checked box27686_6_gram551_checked

def box27686_6_gram537 : Tree 12 := .split 0 0x0 1 7 (-40359845613659) box27686_6_gram538 box27686_6_gram543
theorem box27686_6_gram537_checked : box27686_6_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram536_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram537_run box27686_6_gram537_left_eq box27686_6_gram537_right_eq box27686_6_gram538_checked box27686_6_gram543_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
