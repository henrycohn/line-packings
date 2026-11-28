module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram534_run : box27686_11_gram533_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram533_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram533_left

private def box27686_11_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram533_left 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram534_left : Option (Grid 12) := box27686_11_gram534_leftRows.map Grid.ofRows
private theorem box27686_11_gram534_left_eq : splitChild? row27686Orientation.signs box27686_11_gram533_left 0 0 3 7 (37895192257486) false = box27686_11_gram534_left := by decide +kernel

private def box27686_11_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram533_left 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram534_right : Option (Grid 12) := box27686_11_gram534_rightRows.map Grid.ofRows
private theorem box27686_11_gram534_right_eq : splitChild? row27686Orientation.signs box27686_11_gram533_left 0 0 3 7 (37895192257486) true = box27686_11_gram534_right := by decide +kernel

private def box27686_11_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram534_left.bind (run row27686Orientation.signs 21 0x21738073703221303210217321303210217321303210217321303210217387a121303210817387a12130))).map Grid.toRows)
private def box27686_11_gram535_run0 : Option (Grid 12) := box27686_11_gram535_run0Rows.map Grid.ofRows
private theorem box27686_11_gram535_run0_eq : (box27686_11_gram534_left.bind (run row27686Orientation.signs 21 0x21738073703221303210217321303210217321303210217321303210217387a121303210817387a12130)) = box27686_11_gram535_run0 := by decide +kernel

private theorem box27686_11_gram535_run : box27686_11_gram534_left.bind (run row27686Orientation.signs 21 0x21738073703221303210217321303210217321303210217321303210217387a121303210817387a12130) = box27686_11_gram535_run0 :=
  box27686_11_gram535_run0_eq

private def box27686_11_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram535_run0 0 0 1 7 (-42833702452091) false).map Grid.toRows)
private def box27686_11_gram535_left : Option (Grid 12) := box27686_11_gram535_leftRows.map Grid.ofRows
private theorem box27686_11_gram535_left_eq : splitChild? row27686Orientation.signs box27686_11_gram535_run0 0 0 1 7 (-42833702452091) false = box27686_11_gram535_left := by decide +kernel

private def box27686_11_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram535_run0 0 0 1 7 (-42833702452091) true).map Grid.toRows)
private def box27686_11_gram535_right : Option (Grid 12) := box27686_11_gram535_rightRows.map Grid.ofRows
private theorem box27686_11_gram535_right_eq : splitChild? row27686Orientation.signs box27686_11_gram535_run0 0 0 1 7 (-42833702452091) true = box27686_11_gram535_right := by decide +kernel

private def box27686_11_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram535_left.bind (run row27686Orientation.signs 32 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a180914031918098104387719480949174978381738073703287a1408184719741849091809810321084a791749783817321738073703287a1a471847143717031983021303210))).map Grid.toRows)
private def box27686_11_gram536_run0 : Option (Grid 12) := box27686_11_gram536_run0Rows.map Grid.ofRows
private theorem box27686_11_gram536_run0_eq : (box27686_11_gram535_left.bind (run row27686Orientation.signs 32 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a180914031918098104387719480949174978381738073703287a1408184719741849091809810321084a791749783817321738073703287a1a471847143717031983021303210)) = box27686_11_gram536_run0 := by decide +kernel

private def box27686_11_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram536_run0.bind (run row27686Orientation.signs 25 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a1809140319180))).map Grid.toRows)
private def box27686_11_gram536_run32 : Option (Grid 12) := box27686_11_gram536_run32Rows.map Grid.ofRows
private theorem box27686_11_gram536_run32_eq : (box27686_11_gram536_run0.bind (run row27686Orientation.signs 25 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a1809140319180)) = box27686_11_gram536_run32 := by decide +kernel

private theorem box27686_11_gram536_run : box27686_11_gram535_left.bind (run row27686Orientation.signs 57 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a180914031918098104387719480949174978381738073703287a1408184719741849091809810321084a791749783817321738073703287a1a471847143717031983021303210) = box27686_11_gram536_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a180914031918098104387719480949174978381738073703287a1408184719741849091809810321084a791749783817321738073703287a1a471847143717031983021303210 box27686_11_gram536_run0_eq (box27686_11_gram536_run32_eq)

def box27686_11_gram536 : Tree 12 := .close 57 0xa187719497848174917387a173919781987184718741973184909810719491748193978390839173807387a180914031918098104387719480949174978381738073703287a1408184719741849091809810321084a791749783817321738073703287a1a471847143717031983021303210
private theorem box27686_11_gram536_checked : box27686_11_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram535_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram536_run (by decide +kernel)

private def box27686_11_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram535_right.bind (run row27686Orientation.signs 32 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173217380736182637298327132803287a175a18271923170318621918021303210917497838273817321738073713287a198309230213032108173217321303210))).map Grid.toRows)
private def box27686_11_gram537_run0 : Option (Grid 12) := box27686_11_gram537_run0Rows.map Grid.ofRows
private theorem box27686_11_gram537_run0_eq : (box27686_11_gram535_right.bind (run row27686Orientation.signs 32 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173217380736182637298327132803287a175a18271923170318621918021303210917497838273817321738073713287a198309230213032108173217321303210)) = box27686_11_gram537_run0 := by decide +kernel

private def box27686_11_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram537_run0.bind (run row27686Orientation.signs 31 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173))).map Grid.toRows)
private def box27686_11_gram537_run32 : Option (Grid 12) := box27686_11_gram537_run32Rows.map Grid.ofRows
private theorem box27686_11_gram537_run32_eq : (box27686_11_gram537_run0.bind (run row27686Orientation.signs 31 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173)) = box27686_11_gram537_run32 := by decide +kernel

private theorem box27686_11_gram537_run : box27686_11_gram535_right.bind (run row27686Orientation.signs 63 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173217380736182637298327132803287a175a18271923170318621918021303210917497838273817321738073713287a198309230213032108173217321303210) = box27686_11_gram537_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173217380736182637298327132803287a175a18271923170318621918021303210917497838273817321738073713287a198309230213032108173217321303210 box27686_11_gram537_run0_eq (box27686_11_gram537_run32_eq)

def box27686_11_gram537 : Tree 12 := .close 63 0x98b696748673637276326451973161209810321096b863876187917497838673607276327132803287a15471827170316321213098103210917497838173217380736182637298327132803287a175a18271923170318621918021303210917497838273817321738073713287a198309230213032108173217321303210
private theorem box27686_11_gram537_checked : box27686_11_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram535_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram537_run (by decide +kernel)

def box27686_11_gram535 : Tree 12 := .split 21 0x21738073703221303210217321303210217321303210217321303210217387a121303210817387a12130 1 7 (-42833702452091) box27686_11_gram536 box27686_11_gram537
private theorem box27686_11_gram535_checked : box27686_11_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram534_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram535_run box27686_11_gram535_left_eq box27686_11_gram535_right_eq box27686_11_gram536_checked box27686_11_gram537_checked

private theorem box27686_11_gram538_run : box27686_11_gram534_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram534_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram534_right

private def box27686_11_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram534_right 0 0 1 7 (-42833702452091) false).map Grid.toRows)
private def box27686_11_gram538_left : Option (Grid 12) := box27686_11_gram538_leftRows.map Grid.ofRows
private theorem box27686_11_gram538_left_eq : splitChild? row27686Orientation.signs box27686_11_gram534_right 0 0 1 7 (-42833702452091) false = box27686_11_gram538_left := by decide +kernel

private def box27686_11_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram534_right 0 0 1 7 (-42833702452091) true).map Grid.toRows)
private def box27686_11_gram538_right : Option (Grid 12) := box27686_11_gram538_rightRows.map Grid.ofRows
private theorem box27686_11_gram538_right_eq : splitChild? row27686Orientation.signs box27686_11_gram534_right 0 0 1 7 (-42833702452091) true = box27686_11_gram538_right := by decide +kernel

private def box27686_11_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram538_left.bind (run row27686Orientation.signs 27 0x817487a1849081939173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_11_gram539_run0 : Option (Grid 12) := box27686_11_gram539_run0Rows.map Grid.ofRows
private theorem box27686_11_gram539_run0_eq : (box27686_11_gram538_left.bind (run row27686Orientation.signs 27 0x817487a1849081939173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031)) = box27686_11_gram539_run0 := by decide +kernel

private theorem box27686_11_gram539_run : box27686_11_gram538_left.bind (run row27686Orientation.signs 27 0x817487a1849081939173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031) = box27686_11_gram539_run0 :=
  box27686_11_gram539_run0_eq

def box27686_11_gram539 : Tree 12 := .close 27 0x817487a1849081939173807387a18091408184719031849081909180981091749783807387a1984084a78173807387a1a47184717031
private theorem box27686_11_gram539_checked : box27686_11_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram538_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram539_run (by decide +kernel)

private def box27686_11_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram538_right.bind (run row27686Orientation.signs 16 0x21303210213032102173321081732173703287a1213032102173213032102173))).map Grid.toRows)
private def box27686_11_gram540_run0 : Option (Grid 12) := box27686_11_gram540_run0Rows.map Grid.ofRows
private theorem box27686_11_gram540_run0_eq : (box27686_11_gram538_right.bind (run row27686Orientation.signs 16 0x21303210213032102173321081732173703287a1213032102173213032102173)) = box27686_11_gram540_run0 := by decide +kernel

private theorem box27686_11_gram540_run : box27686_11_gram538_right.bind (run row27686Orientation.signs 16 0x21303210213032102173321081732173703287a1213032102173213032102173) = box27686_11_gram540_run0 :=
  box27686_11_gram540_run0_eq

private def box27686_11_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram540_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram540_left : Option (Grid 12) := box27686_11_gram540_leftRows.map Grid.ofRows
private theorem box27686_11_gram540_left_eq : splitChild? row27686Orientation.signs box27686_11_gram540_run0 0 0 1 10 (42833702452090) false = box27686_11_gram540_left := by decide +kernel

private def box27686_11_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram540_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram540_right : Option (Grid 12) := box27686_11_gram540_rightRows.map Grid.ofRows
private theorem box27686_11_gram540_right_eq : splitChild? row27686Orientation.signs box27686_11_gram540_run0 0 0 1 10 (42833702452090) true = box27686_11_gram540_right := by decide +kernel

private def box27686_11_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram540_left.bind (run row27686Orientation.signs 23 0x4081849098408672637240818490b7949783408184909840827380737653637287a184a184a7817387a175a1a471))).map Grid.toRows)
private def box27686_11_gram541_run0 : Option (Grid 12) := box27686_11_gram541_run0Rows.map Grid.ofRows
private theorem box27686_11_gram541_run0_eq : (box27686_11_gram540_left.bind (run row27686Orientation.signs 23 0x4081849098408672637240818490b7949783408184909840827380737653637287a184a184a7817387a175a1a471)) = box27686_11_gram541_run0 := by decide +kernel

private theorem box27686_11_gram541_run : box27686_11_gram540_left.bind (run row27686Orientation.signs 23 0x4081849098408672637240818490b7949783408184909840827380737653637287a184a184a7817387a175a1a471) = box27686_11_gram541_run0 :=
  box27686_11_gram541_run0_eq

private def box27686_11_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram541_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram541_left : Option (Grid 12) := box27686_11_gram541_leftRows.map Grid.ofRows
private theorem box27686_11_gram541_left_eq : splitChild? row27686Orientation.signs box27686_11_gram541_run0 0 0 3 7 (49902999851959) false = box27686_11_gram541_left := by decide +kernel

private def box27686_11_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram541_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram541_right : Option (Grid 12) := box27686_11_gram541_rightRows.map Grid.ofRows
private theorem box27686_11_gram541_right_eq : splitChild? row27686Orientation.signs box27686_11_gram541_run0 0 0 3 7 (49902999851959) true = box27686_11_gram541_right := by decide +kernel

private def box27686_11_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram541_left.bind (run row27686Orientation.signs 32 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194b18491749783b18382735273917321738073618263727632703287a184a1408163718490984021303210b3a861879783827381732173807376537032a3717031))).map Grid.toRows)
private def box27686_11_gram542_run0 : Option (Grid 12) := box27686_11_gram542_run0Rows.map Grid.ofRows
private theorem box27686_11_gram542_run0_eq : (box27686_11_gram541_left.bind (run row27686Orientation.signs 32 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194b18491749783b18382735273917321738073618263727632703287a184a1408163718490984021303210b3a861879783827381732173807376537032a3717031)) = box27686_11_gram542_run0 := by decide +kernel

private def box27686_11_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram542_run0.bind (run row27686Orientation.signs 32 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194))).map Grid.toRows)
private def box27686_11_gram542_run32 : Option (Grid 12) := box27686_11_gram542_run32Rows.map Grid.ofRows
private theorem box27686_11_gram542_run32_eq : (box27686_11_gram542_run0.bind (run row27686Orientation.signs 32 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194)) = box27686_11_gram542_run32 := by decide +kernel

private def box27686_11_gram542_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram542_run32.bind (run row27686Orientation.signs 11 0x75b3b593b78395737563b382b362763287a1b2a1ba81))).map Grid.toRows)
private def box27686_11_gram542_run64 : Option (Grid 12) := box27686_11_gram542_run64Rows.map Grid.ofRows
private theorem box27686_11_gram542_run64_eq : (box27686_11_gram542_run32.bind (run row27686Orientation.signs 11 0x75b3b593b78395737563b382b362763287a1b2a1ba81)) = box27686_11_gram542_run64 := by decide +kernel

private theorem box27686_11_gram542_run : box27686_11_gram541_left.bind (run row27686Orientation.signs 75 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194b18491749783b18382735273917321738073618263727632703287a184a1408163718490984021303210b3a861879783827381732173807376537032a3717031) = box27686_11_gram542_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194b18491749783b18382735273917321738073618263727632703287a184a1408163718490984021303210b3a861879783827381732173807376537032a3717031 box27686_11_gram542_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194 box27686_11_gram542_run32_eq (box27686_11_gram542_run64_eq))

def box27686_11_gram542 : Tree 12 := .close 75 0x75b3b593b78395737563b382b362763287a1b2a1ba81a271532121303210b3a8ba87638782b6b786b276b1849574b1838673817321736372763287a175a184a154a1b781a481a471a371637184909840213032107194b18491749783b18382735273917321738073618263727632703287a184a1408163718490984021303210b3a861879783827381732173807376537032a3717031
private theorem box27686_11_gram542_checked : box27686_11_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram542_run (by decide +kernel)

private def box27686_11_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram541_right.bind (run row27686Orientation.signs 26 0x82b6b2768673827363727632b78132106387b18486736372763263718490817380736182703287a16187b1838273817321737653))).map Grid.toRows)
private def box27686_11_gram543_run0 : Option (Grid 12) := box27686_11_gram543_run0Rows.map Grid.ofRows
private theorem box27686_11_gram543_run0_eq : (box27686_11_gram541_right.bind (run row27686Orientation.signs 26 0x82b6b2768673827363727632b78132106387b18486736372763263718490817380736182703287a16187b1838273817321737653)) = box27686_11_gram543_run0 := by decide +kernel

private theorem box27686_11_gram543_run : box27686_11_gram541_right.bind (run row27686Orientation.signs 26 0x82b6b2768673827363727632b78132106387b18486736372763263718490817380736182703287a16187b1838273817321737653) = box27686_11_gram543_run0 :=
  box27686_11_gram543_run0_eq

def box27686_11_gram543 : Tree 12 := .close 26 0x82b6b2768673827363727632b78132106387b18486736372763263718490817380736182703287a16187b1838273817321737653
private theorem box27686_11_gram543_checked : box27686_11_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram543_run (by decide +kernel)

def box27686_11_gram541 : Tree 12 := .split 23 0x4081849098408672637240818490b7949783408184909840827380737653637287a184a184a7817387a175a1a471 3 7 (49902999851959) box27686_11_gram542 box27686_11_gram543
private theorem box27686_11_gram541_checked : box27686_11_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram541_run box27686_11_gram541_left_eq box27686_11_gram541_right_eq box27686_11_gram542_checked box27686_11_gram543_checked

private def box27686_11_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram540_right.bind (run row27686Orientation.signs 13 0x8672765363727653637282737653637287a15371817387a175a1))).map Grid.toRows)
private def box27686_11_gram544_run0 : Option (Grid 12) := box27686_11_gram544_run0Rows.map Grid.ofRows
private theorem box27686_11_gram544_run0_eq : (box27686_11_gram540_right.bind (run row27686Orientation.signs 13 0x8672765363727653637282737653637287a15371817387a175a1)) = box27686_11_gram544_run0 := by decide +kernel

private theorem box27686_11_gram544_run : box27686_11_gram540_right.bind (run row27686Orientation.signs 13 0x8672765363727653637282737653637287a15371817387a175a1) = box27686_11_gram544_run0 :=
  box27686_11_gram544_run0_eq

private def box27686_11_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram544_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram544_left : Option (Grid 12) := box27686_11_gram544_leftRows.map Grid.ofRows
private theorem box27686_11_gram544_left_eq : splitChild? row27686Orientation.signs box27686_11_gram544_run0 0 0 3 7 (49902999851959) false = box27686_11_gram544_left := by decide +kernel

private def box27686_11_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram544_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram544_right : Option (Grid 12) := box27686_11_gram544_rightRows.map Grid.ofRows
private theorem box27686_11_gram544_right_eq : splitChild? row27686Orientation.signs box27686_11_gram544_run0 0 0 3 7 (49902999851959) true = box27686_11_gram544_right := by decide +kernel

private def box27686_11_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram544_left.bind (run row27686Orientation.signs 23 0x81766175763263878673763263a8a6858573a653635287a185a185718621213032108273527381732173a3715371))).map Grid.toRows)
private def box27686_11_gram545_run0 : Option (Grid 12) := box27686_11_gram545_run0Rows.map Grid.ofRows
private theorem box27686_11_gram545_run0_eq : (box27686_11_gram544_left.bind (run row27686Orientation.signs 23 0x81766175763263878673763263a8a6858573a653635287a185a185718621213032108273527381732173a3715371)) = box27686_11_gram545_run0 := by decide +kernel

private theorem box27686_11_gram545_run : box27686_11_gram544_left.bind (run row27686Orientation.signs 23 0x81766175763263878673763263a8a6858573a653635287a185a185718621213032108273527381732173a3715371) = box27686_11_gram545_run0 :=
  box27686_11_gram545_run0_eq

def box27686_11_gram545 : Tree 12 := .close 23 0x81766175763263878673763263a8a6858573a653635287a185a185718621213032108273527381732173a3715371
private theorem box27686_11_gram545_checked : box27686_11_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram545_run (by decide +kernel)

private def box27686_11_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram544_right.bind (run row27686Orientation.signs 20 0x9174978391736372987132109174978391737653637298719174978387a191809830817321738073))).map Grid.toRows)
private def box27686_11_gram546_run0 : Option (Grid 12) := box27686_11_gram546_run0Rows.map Grid.ofRows
private theorem box27686_11_gram546_run0_eq : (box27686_11_gram544_right.bind (run row27686Orientation.signs 20 0x9174978391736372987132109174978391737653637298719174978387a191809830817321738073)) = box27686_11_gram546_run0 := by decide +kernel

private theorem box27686_11_gram546_run : box27686_11_gram544_right.bind (run row27686Orientation.signs 20 0x9174978391736372987132109174978391737653637298719174978387a191809830817321738073) = box27686_11_gram546_run0 :=
  box27686_11_gram546_run0_eq

private def box27686_11_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram546_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram546_left : Option (Grid 12) := box27686_11_gram546_leftRows.map Grid.ofRows
private theorem box27686_11_gram546_left_eq : splitChild? row27686Orientation.signs box27686_11_gram546_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram546_left := by decide +kernel

private def box27686_11_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram546_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram546_right : Option (Grid 12) := box27686_11_gram546_rightRows.map Grid.ofRows
private theorem box27686_11_gram546_right_eq : splitChild? row27686Orientation.signs box27686_11_gram546_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram546_right := by decide +kernel

private def box27686_11_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram546_left.bind (run row27686Orientation.signs 32 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871857154716371537143719541973190318490981084a743a761a5a685917497838573527391738173a0738073765387a175a198718571a4715471a37153717031))).map Grid.toRows)
private def box27686_11_gram547_run0 : Option (Grid 12) := box27686_11_gram547_run0Rows.map Grid.ofRows
private theorem box27686_11_gram547_run0_eq : (box27686_11_gram546_left.bind (run row27686Orientation.signs 32 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871857154716371537143719541973190318490981084a743a761a5a685917497838573527391738173a0738073765387a175a198718571a4715471a37153717031)) = box27686_11_gram547_run0 := by decide +kernel

private def box27686_11_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram547_run0.bind (run row27686Orientation.signs 26 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871))).map Grid.toRows)
private def box27686_11_gram547_run32 : Option (Grid 12) := box27686_11_gram547_run32Rows.map Grid.ofRows
private theorem box27686_11_gram547_run32_eq : (box27686_11_gram547_run0.bind (run row27686Orientation.signs 26 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871)) = box27686_11_gram547_run32 := by decide +kernel

private theorem box27686_11_gram547_run : box27686_11_gram546_left.bind (run row27686Orientation.signs 58 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871857154716371537143719541973190318490981084a743a761a5a685917497838573527391738173a0738073765387a175a198718571a4715471a37153717031) = box27686_11_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871857154716371537143719541973190318490981084a743a761a5a685917497838573527391738173a0738073765387a175a198718571a4715471a37153717031 box27686_11_gram547_run0_eq (box27686_11_gram547_run32_eq)

def box27686_11_gram547 : Tree 12 := .close 58 0x9680864086b960a996b884a796a564a5a68584938673957385738073a6536072635287a18791a0918091a981a0814081a9719871857154716371537143719541973190318490981084a743a761a5a685917497838573527391738173a0738073765387a175a198718571a4715471a37153717031
private theorem box27686_11_gram547_checked : box27686_11_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram547_run (by decide +kernel)

private def box27686_11_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram546_right.bind (run row27686Orientation.signs 21 0x817661757632321063a886a5a6858573a653635287a1857153712130321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_11_gram548_run0 : Option (Grid 12) := box27686_11_gram548_run0Rows.map Grid.ofRows
private theorem box27686_11_gram548_run0_eq : (box27686_11_gram546_right.bind (run row27686Orientation.signs 21 0x817661757632321063a886a5a6858573a653635287a1857153712130321052738173217375a1a3715371)) = box27686_11_gram548_run0 := by decide +kernel

private theorem box27686_11_gram548_run : box27686_11_gram546_right.bind (run row27686Orientation.signs 21 0x817661757632321063a886a5a6858573a653635287a1857153712130321052738173217375a1a3715371) = box27686_11_gram548_run0 :=
  box27686_11_gram548_run0_eq

def box27686_11_gram548 : Tree 12 := .close 21 0x817661757632321063a886a5a6858573a653635287a1857153712130321052738173217375a1a3715371
private theorem box27686_11_gram548_checked : box27686_11_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram548_run (by decide +kernel)

def box27686_11_gram546 : Tree 12 := .split 20 0x9174978391736372987132109174978391737653637298719174978387a191809830817321738073 1 7 (-31178645585804) box27686_11_gram547 box27686_11_gram548
private theorem box27686_11_gram546_checked : box27686_11_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram546_run box27686_11_gram546_left_eq box27686_11_gram546_right_eq box27686_11_gram547_checked box27686_11_gram548_checked

def box27686_11_gram544 : Tree 12 := .split 13 0x8672765363727653637282737653637287a15371817387a175a1 3 7 (49902999851959) box27686_11_gram545 box27686_11_gram546
private theorem box27686_11_gram544_checked : box27686_11_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram544_run box27686_11_gram544_left_eq box27686_11_gram544_right_eq box27686_11_gram545_checked box27686_11_gram546_checked

def box27686_11_gram540 : Tree 12 := .split 16 0x21303210213032102173321081732173703287a1213032102173213032102173 1 10 (42833702452090) box27686_11_gram541 box27686_11_gram544
private theorem box27686_11_gram540_checked : box27686_11_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram538_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram540_run box27686_11_gram540_left_eq box27686_11_gram540_right_eq box27686_11_gram541_checked box27686_11_gram544_checked

def box27686_11_gram538 : Tree 12 := .split 0 0x0 1 7 (-42833702452091) box27686_11_gram539 box27686_11_gram540
private theorem box27686_11_gram538_checked : box27686_11_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram538_run box27686_11_gram538_left_eq box27686_11_gram538_right_eq box27686_11_gram539_checked box27686_11_gram540_checked

def box27686_11_gram534 : Tree 12 := .split 0 0x0 3 7 (37895192257486) box27686_11_gram535 box27686_11_gram538
theorem box27686_11_gram534_checked : box27686_11_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram534_run box27686_11_gram534_left_eq box27686_11_gram534_right_eq box27686_11_gram535_checked box27686_11_gram538_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
