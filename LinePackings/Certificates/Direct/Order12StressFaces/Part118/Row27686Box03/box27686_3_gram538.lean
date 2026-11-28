module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram538_run : box27686_3_gram522_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram522_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram522_right

private def box27686_3_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram522_right 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram538_left : Option (Grid 12) := box27686_3_gram538_leftRows.map Grid.ofRows
private theorem box27686_3_gram538_left_eq : splitChild? row27686Orientation.signs box27686_3_gram522_right 0 0 3 7 (95474591658269) false = box27686_3_gram538_left := by decide +kernel

private def box27686_3_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram522_right 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram538_right : Option (Grid 12) := box27686_3_gram538_rightRows.map Grid.ofRows
private theorem box27686_3_gram538_right_eq : splitChild? row27686Orientation.signs box27686_3_gram522_right 0 0 3 7 (95474591658269) true = box27686_3_gram538_right := by decide +kernel

private def box27686_3_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram538_left.bind (run row27686Orientation.signs 3 0x327092307031))).map Grid.toRows)
private def box27686_3_gram539_run0 : Option (Grid 12) := box27686_3_gram539_run0Rows.map Grid.ofRows
private theorem box27686_3_gram539_run0_eq : (box27686_3_gram538_left.bind (run row27686Orientation.signs 3 0x327092307031)) = box27686_3_gram539_run0 := by decide +kernel

private theorem box27686_3_gram539_run : box27686_3_gram538_left.bind (run row27686Orientation.signs 3 0x327092307031) = box27686_3_gram539_run0 :=
  box27686_3_gram539_run0_eq

private def box27686_3_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram539_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram539_left : Option (Grid 12) := box27686_3_gram539_leftRows.map Grid.ofRows
private theorem box27686_3_gram539_left_eq : splitChild? row27686Orientation.signs box27686_3_gram539_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram539_left := by decide +kernel

private def box27686_3_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram539_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram539_right : Option (Grid 12) := box27686_3_gram539_rightRows.map Grid.ofRows
private theorem box27686_3_gram539_right_eq : splitChild? row27686Orientation.signs box27686_3_gram539_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram539_right := by decide +kernel

private def box27686_3_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram539_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840917497835273807387a184a1403184938193a98391435371437198a084a0a9803270a940984084a743a7a974a273a0738073a07287a175a1a471a37197317031))).map Grid.toRows)
private def box27686_3_gram540_run0 : Option (Grid 12) := box27686_3_gram540_run0Rows.map Grid.ofRows
private theorem box27686_3_gram540_run0_eq : (box27686_3_gram539_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840917497835273807387a184a1403184938193a98391435371437198a084a0a9803270a940984084a743a7a974a273a0738073a07287a175a1a471a37197317031)) = box27686_3_gram540_run0 := by decide +kernel

private def box27686_3_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram540_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840))).map Grid.toRows)
private def box27686_3_gram540_run32 : Option (Grid 12) := box27686_3_gram540_run32Rows.map Grid.ofRows
private theorem box27686_3_gram540_run32_eq : (box27686_3_gram540_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840)) = box27686_3_gram540_run32 := by decide +kernel

private def box27686_3_gram540_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram540_run32.bind (run row27686Orientation.signs 17 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597))).map Grid.toRows)
private def box27686_3_gram540_run64 : Option (Grid 12) := box27686_3_gram540_run64Rows.map Grid.ofRows
private theorem box27686_3_gram540_run64_eq : (box27686_3_gram540_run32.bind (run row27686Orientation.signs 17 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597)) = box27686_3_gram540_run64 := by decide +kernel

private theorem box27686_3_gram540_run : box27686_3_gram539_left.bind (run row27686Orientation.signs 81 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840917497835273807387a184a1403184938193a98391435371437198a084a0a9803270a940984084a743a7a974a273a0738073a07287a175a1a471a37197317031) = box27686_3_gram540_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840917497835273807387a184a1403184938193a98391435371437198a084a0a9803270a940984084a743a7a974a273a0738073a07287a175a1a471a37197317031 box27686_3_gram540_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840 box27686_3_gram540_run32_eq (box27686_3_gram540_run64_eq))

def box27686_3_gram540 : Tree 12 := .close 81 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a09840b198b597b297b197b1849174819397839173b7819571847187419731903192a084909840b184a9749174b7939783b1838173807387a1847190318490b398819391739840917497835273807387a184a1403184938193a98391435371437198a084a0a9803270a940984084a743a7a974a273a0738073a07287a175a1a471a37197317031
private theorem box27686_3_gram540_checked : box27686_3_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram539_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram540_run (by decide +kernel)

private def box27686_3_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram539_right.bind (run row27686Orientation.signs 8 0x21303210213032102130327021737031))).map Grid.toRows)
private def box27686_3_gram541_run0 : Option (Grid 12) := box27686_3_gram541_run0Rows.map Grid.ofRows
private theorem box27686_3_gram541_run0_eq : (box27686_3_gram539_right.bind (run row27686Orientation.signs 8 0x21303210213032102130327021737031)) = box27686_3_gram541_run0 := by decide +kernel

private theorem box27686_3_gram541_run : box27686_3_gram539_right.bind (run row27686Orientation.signs 8 0x21303210213032102130327021737031) = box27686_3_gram541_run0 :=
  box27686_3_gram541_run0_eq

private def box27686_3_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram541_run0 0 0 1 10 (98039955711042) false).map Grid.toRows)
private def box27686_3_gram541_left : Option (Grid 12) := box27686_3_gram541_leftRows.map Grid.ofRows
private theorem box27686_3_gram541_left_eq : splitChild? row27686Orientation.signs box27686_3_gram541_run0 0 0 1 10 (98039955711042) false = box27686_3_gram541_left := by decide +kernel

private def box27686_3_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram541_run0 0 0 1 10 (98039955711042) true).map Grid.toRows)
private def box27686_3_gram541_right : Option (Grid 12) := box27686_3_gram541_rightRows.map Grid.ofRows
private theorem box27686_3_gram541_right_eq : splitChild? row27686Orientation.signs box27686_3_gram541_run0 0 0 1 10 (98039955711042) true = box27686_3_gram541_right := by decide +kernel

private def box27686_3_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram541_left.bind (run row27686Orientation.signs 6 0x87a1817387a1817387a175a1))).map Grid.toRows)
private def box27686_3_gram542_run0 : Option (Grid 12) := box27686_3_gram542_run0Rows.map Grid.ofRows
private theorem box27686_3_gram542_run0_eq : (box27686_3_gram541_left.bind (run row27686Orientation.signs 6 0x87a1817387a1817387a175a1)) = box27686_3_gram542_run0 := by decide +kernel

private theorem box27686_3_gram542_run : box27686_3_gram541_left.bind (run row27686Orientation.signs 6 0x87a1817387a1817387a175a1) = box27686_3_gram542_run0 :=
  box27686_3_gram542_run0_eq

private def box27686_3_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram542_run0 0 0 3 7 (89416138141929) false).map Grid.toRows)
private def box27686_3_gram542_left : Option (Grid 12) := box27686_3_gram542_leftRows.map Grid.ofRows
private theorem box27686_3_gram542_left_eq : splitChild? row27686Orientation.signs box27686_3_gram542_run0 0 0 3 7 (89416138141929) false = box27686_3_gram542_left := by decide +kernel

private def box27686_3_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram542_run0 0 0 3 7 (89416138141929) true).map Grid.toRows)
private def box27686_3_gram542_right : Option (Grid 12) := box27686_3_gram542_rightRows.map Grid.ofRows
private theorem box27686_3_gram542_right_eq : splitChild? row27686Orientation.signs box27686_3_gram542_run0 0 0 3 7 (89416138141929) true = box27686_3_gram542_right := by decide +kernel

private def box27686_3_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram542_left.bind (run row27686Orientation.signs 27 0x768387636372763287a17681321063a886a561a581732173a6537653635287a163203210a68585735273817321736072a37153713270))).map Grid.toRows)
private def box27686_3_gram543_run0 : Option (Grid 12) := box27686_3_gram543_run0Rows.map Grid.ofRows
private theorem box27686_3_gram543_run0_eq : (box27686_3_gram542_left.bind (run row27686Orientation.signs 27 0x768387636372763287a17681321063a886a561a581732173a6537653635287a163203210a68585735273817321736072a37153713270)) = box27686_3_gram543_run0 := by decide +kernel

private theorem box27686_3_gram543_run : box27686_3_gram542_left.bind (run row27686Orientation.signs 27 0x768387636372763287a17681321063a886a561a581732173a6537653635287a163203210a68585735273817321736072a37153713270) = box27686_3_gram543_run0 :=
  box27686_3_gram543_run0_eq

def box27686_3_gram543 : Tree 12 := .close 27 0x768387636372763287a17681321063a886a561a581732173a6537653635287a163203210a68585735273817321736072a37153713270
private theorem box27686_3_gram543_checked : box27686_3_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram542_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram543_run (by decide +kernel)

private def box27686_3_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram542_right.bind (run row27686Orientation.signs 26 0x857676858675856276328671762163a886a561a5a685826582735273a65386537653635232706320857352736072a37153717031))).map Grid.toRows)
private def box27686_3_gram544_run0 : Option (Grid 12) := box27686_3_gram544_run0Rows.map Grid.ofRows
private theorem box27686_3_gram544_run0_eq : (box27686_3_gram542_right.bind (run row27686Orientation.signs 26 0x857676858675856276328671762163a886a561a5a685826582735273a65386537653635232706320857352736072a37153717031)) = box27686_3_gram544_run0 := by decide +kernel

private theorem box27686_3_gram544_run : box27686_3_gram542_right.bind (run row27686Orientation.signs 26 0x857676858675856276328671762163a886a561a5a685826582735273a65386537653635232706320857352736072a37153717031) = box27686_3_gram544_run0 :=
  box27686_3_gram544_run0_eq

def box27686_3_gram544 : Tree 12 := .close 26 0x857676858675856276328671762163a886a561a5a685826582735273a65386537653635232706320857352736072a37153717031
private theorem box27686_3_gram544_checked : box27686_3_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram542_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram544_run (by decide +kernel)

def box27686_3_gram542 : Tree 12 := .split 6 0x87a1817387a1817387a175a1 3 7 (89416138141929) box27686_3_gram543 box27686_3_gram544
private theorem box27686_3_gram542_checked : box27686_3_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram542_run box27686_3_gram542_left_eq box27686_3_gram542_right_eq box27686_3_gram543_checked box27686_3_gram544_checked

private def box27686_3_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram541_right.bind (run row27686Orientation.signs 12 0x87a184a1403184a743a7a273817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_3_gram545_run0 : Option (Grid 12) := box27686_3_gram545_run0Rows.map Grid.ofRows
private theorem box27686_3_gram545_run0_eq : (box27686_3_gram541_right.bind (run row27686Orientation.signs 12 0x87a184a1403184a743a7a273817387a175a154a1a471a371)) = box27686_3_gram545_run0 := by decide +kernel

private theorem box27686_3_gram545_run : box27686_3_gram541_right.bind (run row27686Orientation.signs 12 0x87a184a1403184a743a7a273817387a175a154a1a471a371) = box27686_3_gram545_run0 :=
  box27686_3_gram545_run0_eq

private def box27686_3_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram545_run0 0 0 3 7 (89416138141929) false).map Grid.toRows)
private def box27686_3_gram545_left : Option (Grid 12) := box27686_3_gram545_leftRows.map Grid.ofRows
private theorem box27686_3_gram545_left_eq : splitChild? row27686Orientation.signs box27686_3_gram545_run0 0 0 3 7 (89416138141929) false = box27686_3_gram545_left := by decide +kernel

private def box27686_3_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram545_run0 0 0 3 7 (89416138141929) true).map Grid.toRows)
private def box27686_3_gram545_right : Option (Grid 12) := box27686_3_gram545_rightRows.map Grid.ofRows
private theorem box27686_3_gram545_right_eq : splitChild? row27686Orientation.signs box27686_3_gram545_run0 0 0 3 7 (89416138141929) true = box27686_3_gram545_right := by decide +kernel

private def box27686_3_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram545_left.bind (run row27686Orientation.signs 32 0x857686a576858573856287a1a671867182618621762161a5a68582658273527381732173a65386537653635287a132a063208573a27352738173a073a0726072a37153717031))).map Grid.toRows)
private def box27686_3_gram546_run0 : Option (Grid 12) := box27686_3_gram546_run0Rows.map Grid.ofRows
private theorem box27686_3_gram546_run0_eq : (box27686_3_gram545_left.bind (run row27686Orientation.signs 32 0x857686a576858573856287a1a671867182618621762161a5a68582658273527381732173a65386537653635287a132a063208573a27352738173a073a0726072a37153717031)) = box27686_3_gram546_run0 := by decide +kernel

private def box27686_3_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram546_run0.bind (run row27686Orientation.signs 3 0x857686a57685))).map Grid.toRows)
private def box27686_3_gram546_run32 : Option (Grid 12) := box27686_3_gram546_run32Rows.map Grid.ofRows
private theorem box27686_3_gram546_run32_eq : (box27686_3_gram546_run0.bind (run row27686Orientation.signs 3 0x857686a57685)) = box27686_3_gram546_run32 := by decide +kernel

private theorem box27686_3_gram546_run : box27686_3_gram545_left.bind (run row27686Orientation.signs 35 0x857686a576858573856287a1a671867182618621762161a5a68582658273527381732173a65386537653635287a132a063208573a27352738173a073a0726072a37153717031) = box27686_3_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x857686a576858573856287a1a671867182618621762161a5a68582658273527381732173a65386537653635287a132a063208573a27352738173a073a0726072a37153717031 box27686_3_gram546_run0_eq (box27686_3_gram546_run32_eq)

def box27686_3_gram546 : Tree 12 := .close 35 0x857686a576858573856287a1a671867182618621762161a5a68582658273527381732173a65386537653635287a132a063208573a27352738173a073a0726072a37153717031
private theorem box27686_3_gram546_checked : box27686_3_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram546_run (by decide +kernel)

private def box27686_3_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram545_right.bind (run row27686Orientation.signs 32 0x98b69675867195417621762060a996b886a561a5a685a97497838573a65386536352605287a150a132a0984063208573a273527381732173a073807350739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_3_gram547_run0 : Option (Grid 12) := box27686_3_gram547_run0Rows.map Grid.ofRows
private theorem box27686_3_gram547_run0_eq : (box27686_3_gram545_right.bind (run row27686Orientation.signs 32 0x98b69675867195417621762060a996b886a561a5a685a97497838573a65386536352605287a150a132a0984063208573a273527381732173a073807350739143a0726072a371537143717031)) = box27686_3_gram547_run0 := by decide +kernel

private def box27686_3_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram547_run0.bind (run row27686Orientation.signs 6 0x98b696758671954176217620))).map Grid.toRows)
private def box27686_3_gram547_run32 : Option (Grid 12) := box27686_3_gram547_run32Rows.map Grid.ofRows
private theorem box27686_3_gram547_run32_eq : (box27686_3_gram547_run0.bind (run row27686Orientation.signs 6 0x98b696758671954176217620)) = box27686_3_gram547_run32 := by decide +kernel

private theorem box27686_3_gram547_run : box27686_3_gram545_right.bind (run row27686Orientation.signs 38 0x98b69675867195417621762060a996b886a561a5a685a97497838573a65386536352605287a150a132a0984063208573a273527381732173a073807350739143a0726072a371537143717031) = box27686_3_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b69675867195417621762060a996b886a561a5a685a97497838573a65386536352605287a150a132a0984063208573a273527381732173a073807350739143a0726072a371537143717031 box27686_3_gram547_run0_eq (box27686_3_gram547_run32_eq)

def box27686_3_gram547 : Tree 12 := .close 38 0x98b69675867195417621762060a996b886a561a5a685a97497838573a65386536352605287a150a132a0984063208573a273527381732173a073807350739143a0726072a371537143717031
private theorem box27686_3_gram547_checked : box27686_3_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram547_run (by decide +kernel)

def box27686_3_gram545 : Tree 12 := .split 12 0x87a184a1403184a743a7a273817387a175a154a1a471a371 3 7 (89416138141929) box27686_3_gram546 box27686_3_gram547
private theorem box27686_3_gram545_checked : box27686_3_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram545_run box27686_3_gram545_left_eq box27686_3_gram545_right_eq box27686_3_gram546_checked box27686_3_gram547_checked

def box27686_3_gram541 : Tree 12 := .split 8 0x21303210213032102130327021737031 1 10 (98039955711042) box27686_3_gram542 box27686_3_gram545
private theorem box27686_3_gram541_checked : box27686_3_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram541_run box27686_3_gram541_left_eq box27686_3_gram541_right_eq box27686_3_gram542_checked box27686_3_gram545_checked

def box27686_3_gram539 : Tree 12 := .split 3 0x327092307031 1 7 (-27048756216819) box27686_3_gram540 box27686_3_gram541
private theorem box27686_3_gram539_checked : box27686_3_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram538_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram539_run box27686_3_gram539_left_eq box27686_3_gram539_right_eq box27686_3_gram540_checked box27686_3_gram541_checked

private def box27686_3_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram538_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_3_gram548_run0 : Option (Grid 12) := box27686_3_gram548_run0Rows.map Grid.ofRows
private theorem box27686_3_gram548_run0_eq : (box27686_3_gram538_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_3_gram548_run0 := by decide +kernel

private theorem box27686_3_gram548_run : box27686_3_gram538_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_3_gram548_run0 :=
  box27686_3_gram548_run0_eq

private def box27686_3_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram548_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram548_left : Option (Grid 12) := box27686_3_gram548_leftRows.map Grid.ofRows
private theorem box27686_3_gram548_left_eq : splitChild? row27686Orientation.signs box27686_3_gram548_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram548_left := by decide +kernel

private def box27686_3_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram548_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram548_right : Option (Grid 12) := box27686_3_gram548_rightRows.map Grid.ofRows
private theorem box27686_3_gram548_right_eq : splitChild? row27686Orientation.signs box27686_3_gram548_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram548_right := by decide +kernel

private def box27686_3_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram548_left.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a08490984091748193978387a1a2715341403184a09174849381939783a2732173914354714371403198a0a9803270a94043a7a974a0738073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_3_gram549_run0 : Option (Grid 12) := box27686_3_gram549_run0Rows.map Grid.ofRows
private theorem box27686_3_gram549_run0_eq : (box27686_3_gram548_left.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a08490984091748193978387a1a2715341403184a09174849381939783a2732173914354714371403198a0a9803270a94043a7a974a0738073a07287a175a1a471a3717031)) = box27686_3_gram549_run0 := by decide +kernel

private def box27686_3_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram549_run0.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a084909840))).map Grid.toRows)
private def box27686_3_gram549_run32 : Option (Grid 12) := box27686_3_gram549_run32Rows.map Grid.ofRows
private theorem box27686_3_gram549_run32_eq : (box27686_3_gram549_run0.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a084909840)) = box27686_3_gram549_run32 := by decide +kernel

private def box27686_3_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram549_run32.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b183917381738073))).map Grid.toRows)
private def box27686_3_gram549_run64 : Option (Grid 12) := box27686_3_gram549_run64Rows.map Grid.ofRows
private theorem box27686_3_gram549_run64_eq : (box27686_3_gram549_run32.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b183917381738073)) = box27686_3_gram549_run64 := by decide +kernel

private def box27686_3_gram549_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram549_run64.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297))).map Grid.toRows)
private def box27686_3_gram549_run96 : Option (Grid 12) := box27686_3_gram549_run96Rows.map Grid.ofRows
private theorem box27686_3_gram549_run96_eq : (box27686_3_gram549_run64.bind (run row27686Orientation.signs 32 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297)) = box27686_3_gram549_run96 := by decide +kernel

private def box27686_3_gram549_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram549_run96.bind (run row27686Orientation.signs 28 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9))).map Grid.toRows)
private def box27686_3_gram549_run128 : Option (Grid 12) := box27686_3_gram549_run128Rows.map Grid.ofRows
private theorem box27686_3_gram549_run128_eq : (box27686_3_gram549_run96.bind (run row27686Orientation.signs 28 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9)) = box27686_3_gram549_run128 := by decide +kernel

private theorem box27686_3_gram549_run : box27686_3_gram548_left.bind (run row27686Orientation.signs 156 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a08490984091748193978387a1a2715341403184a09174849381939783a2732173914354714371403198a0a9803270a94043a7a974a0738073a07287a175a1a471a3717031) = box27686_3_gram549_run128 :=
  run_from_eq row27686Orientation.signs 32 124 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a08490984091748193978387a1a2715341403184a09174849381939783a2732173914354714371403198a0a9803270a94043a7a974a0738073a07287a175a1a471a3717031 box27686_3_gram549_run0_eq (run_from_eq row27686Orientation.signs 32 92 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a084909840 box27686_3_gram549_run32_eq (run_from_eq row27686Orientation.signs 32 60 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b183917381738073 box27686_3_gram549_run64_eq (run_from_eq row27686Orientation.signs 32 28 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297 box27686_3_gram549_run96_eq (box27686_3_gram549_run128_eq))))

def box27686_3_gram549 : Tree 12 := .close 156 0xb562b532b28182712180b398b198b19752b6b2658265917481939783527391738173807387a1b781857185419731873184909840864086b9b19882a7b597b29752b6b1849174819397838173807396726472607287a1b7816481408195718471954197318731903192a042a08490a9809840b198b597b297b184917481939783917381738073765387a1b781408195718471954197318731903192a08490a9809840b198b197b184a974917481939783b18391738173807387a1b781408184719731873184909840b398b1849174b79381939783b1838173807387a18471873198406320b398917481939783607287a1873184a08490984091748193978387a1a2715341403184a09174849381939783a2732173914354714371403198a0a9803270a94043a7a974a0738073a07287a175a1a471a3717031
private theorem box27686_3_gram549_checked : box27686_3_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram549_run (by decide +kernel)

private def box27686_3_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram548_right.bind (run row27686Orientation.signs 10 0x21739143a07253713270a27375a1a37143717031))).map Grid.toRows)
private def box27686_3_gram550_run0 : Option (Grid 12) := box27686_3_gram550_run0Rows.map Grid.ofRows
private theorem box27686_3_gram550_run0_eq : (box27686_3_gram548_right.bind (run row27686Orientation.signs 10 0x21739143a07253713270a27375a1a37143717031)) = box27686_3_gram550_run0 := by decide +kernel

private theorem box27686_3_gram550_run : box27686_3_gram548_right.bind (run row27686Orientation.signs 10 0x21739143a07253713270a27375a1a37143717031) = box27686_3_gram550_run0 :=
  box27686_3_gram550_run0_eq

private def box27686_3_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram550_run0 0 0 1 10 (98039955711042) false).map Grid.toRows)
private def box27686_3_gram550_left : Option (Grid 12) := box27686_3_gram550_leftRows.map Grid.ofRows
private theorem box27686_3_gram550_left_eq : splitChild? row27686Orientation.signs box27686_3_gram550_run0 0 0 1 10 (98039955711042) false = box27686_3_gram550_left := by decide +kernel

private def box27686_3_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram550_run0 0 0 1 10 (98039955711042) true).map Grid.toRows)
private def box27686_3_gram550_right : Option (Grid 12) := box27686_3_gram550_rightRows.map Grid.ofRows
private theorem box27686_3_gram550_right_eq : splitChild? row27686Orientation.signs box27686_3_gram550_run0 0 0 1 10 (98039955711042) true = box27686_3_gram550_right := by decide +kernel

private def box27686_3_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram550_left.bind (run row27686Orientation.signs 19 0xa271984084a1954184a084905471765140519830a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_3_gram551_run0 : Option (Grid 12) := box27686_3_gram551_run0Rows.map Grid.ofRows
private theorem box27686_3_gram551_run0_eq : (box27686_3_gram550_left.bind (run row27686Orientation.signs 19 0xa271984084a1954184a084905471765140519830a0738073507387a175a154a150a1a471a371)) = box27686_3_gram551_run0 := by decide +kernel

private theorem box27686_3_gram551_run : box27686_3_gram550_left.bind (run row27686Orientation.signs 19 0xa271984084a1954184a084905471765140519830a0738073507387a175a154a150a1a471a371) = box27686_3_gram551_run0 :=
  box27686_3_gram551_run0_eq

private def box27686_3_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram551_run0 0 0 3 7 (101533045174608) false).map Grid.toRows)
private def box27686_3_gram551_left : Option (Grid 12) := box27686_3_gram551_leftRows.map Grid.ofRows
private theorem box27686_3_gram551_left_eq : splitChild? row27686Orientation.signs box27686_3_gram551_run0 0 0 3 7 (101533045174608) false = box27686_3_gram551_left := by decide +kernel

private def box27686_3_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram551_run0 0 0 3 7 (101533045174608) true).map Grid.toRows)
private def box27686_3_gram551_right : Option (Grid 12) := box27686_3_gram551_rightRows.map Grid.ofRows
private theorem box27686_3_gram551_right_eq : splitChild? row27686Orientation.signs box27686_3_gram551_run0 0 0 3 7 (101533045174608) true = box27686_3_gram551_right := by decide +kernel

private def box27686_3_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram551_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084903270632043a7a974a983978352738173a073807350739753a0726072a371537170313270))).map Grid.toRows)
private def box27686_3_gram552_run0 : Option (Grid 12) := box27686_3_gram552_run0Rows.map Grid.ofRows
private theorem box27686_3_gram552_run0_eq : (box27686_3_gram551_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084903270632043a7a974a983978352738173a073807350739753a0726072a371537170313270)) = box27686_3_gram552_run0 := by decide +kernel

private def box27686_3_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram552_run0.bind (run row27686Orientation.signs 12 0x98b6967586759783857387a195417621984096b886a561a5))).map Grid.toRows)
private def box27686_3_gram552_run32 : Option (Grid 12) := box27686_3_gram552_run32Rows.map Grid.ofRows
private theorem box27686_3_gram552_run32_eq : (box27686_3_gram552_run0.bind (run row27686Orientation.signs 12 0x98b6967586759783857387a195417621984096b886a561a5)) = box27686_3_gram552_run32 := by decide +kernel

private theorem box27686_3_gram552_run : box27686_3_gram551_left.bind (run row27686Orientation.signs 44 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084903270632043a7a974a983978352738173a073807350739753a0726072a371537170313270) = box27686_3_gram552_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084903270632043a7a974a983978352738173a073807350739753a0726072a371537170313270 box27686_3_gram552_run0_eq (box27686_3_gram552_run32_eq)

def box27686_3_gram552 : Tree 12 := .close 44 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a14051503198a084903270632043a7a974a983978352738173a073807350739753a0726072a371537170313270
private theorem box27686_3_gram552_checked : box27686_3_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram551_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram552_run (by decide +kernel)

private def box27686_3_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram551_right.bind (run row27686Orientation.signs 32 0x409898b69675867597834051762184a0984096b821a786a561a5857380739753a6537653635287a150a1a271954184a0984063205273817321739143a07260724051503184a0327032a7a0738073a371537143717031))).map Grid.toRows)
private def box27686_3_gram553_run0 : Option (Grid 12) := box27686_3_gram553_run0Rows.map Grid.ofRows
private theorem box27686_3_gram553_run0_eq : (box27686_3_gram551_right.bind (run row27686Orientation.signs 32 0x409898b69675867597834051762184a0984096b821a786a561a5857380739753a6537653635287a150a1a271954184a0984063205273817321739143a07260724051503184a0327032a7a0738073a371537143717031)) = box27686_3_gram553_run0 := by decide +kernel

private def box27686_3_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram553_run0.bind (run row27686Orientation.signs 11 0x409898b69675867597834051762184a0984096b821a7))).map Grid.toRows)
private def box27686_3_gram553_run32 : Option (Grid 12) := box27686_3_gram553_run32Rows.map Grid.ofRows
private theorem box27686_3_gram553_run32_eq : (box27686_3_gram553_run0.bind (run row27686Orientation.signs 11 0x409898b69675867597834051762184a0984096b821a7)) = box27686_3_gram553_run32 := by decide +kernel

private theorem box27686_3_gram553_run : box27686_3_gram551_right.bind (run row27686Orientation.signs 43 0x409898b69675867597834051762184a0984096b821a786a561a5857380739753a6537653635287a150a1a271954184a0984063205273817321739143a07260724051503184a0327032a7a0738073a371537143717031) = box27686_3_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b69675867597834051762184a0984096b821a786a561a5857380739753a6537653635287a150a1a271954184a0984063205273817321739143a07260724051503184a0327032a7a0738073a371537143717031 box27686_3_gram553_run0_eq (box27686_3_gram553_run32_eq)

def box27686_3_gram553 : Tree 12 := .close 43 0x409898b69675867597834051762184a0984096b821a786a561a5857380739753a6537653635287a150a1a271954184a0984063205273817321739143a07260724051503184a0327032a7a0738073a371537143717031
private theorem box27686_3_gram553_checked : box27686_3_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram553_run (by decide +kernel)

def box27686_3_gram551 : Tree 12 := .split 19 0xa271984084a1954184a084905471765140519830a0738073507387a175a154a150a1a471a371 3 7 (101533045174608) box27686_3_gram552 box27686_3_gram553
private theorem box27686_3_gram551_checked : box27686_3_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram551_run box27686_3_gram551_left_eq box27686_3_gram551_right_eq box27686_3_gram552_checked box27686_3_gram553_checked

private def box27686_3_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram550_right.bind (run row27686Orientation.signs 11 0x21a7a27121a7a271213032a721a787a175a1a371a271))).map Grid.toRows)
private def box27686_3_gram554_run0 : Option (Grid 12) := box27686_3_gram554_run0Rows.map Grid.ofRows
private theorem box27686_3_gram554_run0_eq : (box27686_3_gram550_right.bind (run row27686Orientation.signs 11 0x21a7a27121a7a271213032a721a787a175a1a371a271)) = box27686_3_gram554_run0 := by decide +kernel

private theorem box27686_3_gram554_run : box27686_3_gram550_right.bind (run row27686Orientation.signs 11 0x21a7a27121a7a271213032a721a787a175a1a371a271) = box27686_3_gram554_run0 :=
  box27686_3_gram554_run0_eq

private def box27686_3_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram554_run0 0 0 3 7 (101533045174608) false).map Grid.toRows)
private def box27686_3_gram554_left : Option (Grid 12) := box27686_3_gram554_leftRows.map Grid.ofRows
private theorem box27686_3_gram554_left_eq : splitChild? row27686Orientation.signs box27686_3_gram554_run0 0 0 3 7 (101533045174608) false = box27686_3_gram554_left := by decide +kernel

private def box27686_3_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram554_run0 0 0 3 7 (101533045174608) true).map Grid.toRows)
private def box27686_3_gram554_right : Option (Grid 12) := box27686_3_gram554_rightRows.map Grid.ofRows
private theorem box27686_3_gram554_right_eq : splitChild? row27686Orientation.signs box27686_3_gram554_run0 0 0 3 7 (101533045174608) true = box27686_3_gram554_right := by decide +kernel

private def box27686_3_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram554_left.bind (run row27686Orientation.signs 32 0x86a58573856287a152a1a671867182718261862176212130321021a761a5a68582658573827352738173a6538653635287a152a1a27132a021306320321032a721a78573a27352738173a073a0726072a3715371a271703121303210))).map Grid.toRows)
private def box27686_3_gram555_run0 : Option (Grid 12) := box27686_3_gram555_run0Rows.map Grid.ofRows
private theorem box27686_3_gram555_run0_eq : (box27686_3_gram554_left.bind (run row27686Orientation.signs 32 0x86a58573856287a152a1a671867182718261862176212130321021a761a5a68582658573827352738173a6538653635287a152a1a27132a021306320321032a721a78573a27352738173a073a0726072a3715371a271703121303210)) = box27686_3_gram555_run0 := by decide +kernel

private def box27686_3_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram555_run0.bind (run row27686Orientation.signs 14 0x86a58573856287a152a1a671867182718261862176212130321021a7))).map Grid.toRows)
private def box27686_3_gram555_run32 : Option (Grid 12) := box27686_3_gram555_run32Rows.map Grid.ofRows
private theorem box27686_3_gram555_run32_eq : (box27686_3_gram555_run0.bind (run row27686Orientation.signs 14 0x86a58573856287a152a1a671867182718261862176212130321021a7)) = box27686_3_gram555_run32 := by decide +kernel

private theorem box27686_3_gram555_run : box27686_3_gram554_left.bind (run row27686Orientation.signs 46 0x86a58573856287a152a1a671867182718261862176212130321021a761a5a68582658573827352738173a6538653635287a152a1a27132a021306320321032a721a78573a27352738173a073a0726072a3715371a271703121303210) = box27686_3_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86a58573856287a152a1a671867182718261862176212130321021a761a5a68582658573827352738173a6538653635287a152a1a27132a021306320321032a721a78573a27352738173a073a0726072a3715371a271703121303210 box27686_3_gram555_run0_eq (box27686_3_gram555_run32_eq)

def box27686_3_gram555 : Tree 12 := .close 46 0x86a58573856287a152a1a671867182718261862176212130321021a761a5a68582658573827352738173a6538653635287a152a1a27132a021306320321032a721a78573a27352738173a073a0726072a3715371a271703121303210
private theorem box27686_3_gram555_checked : box27686_3_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram554_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram555_run (by decide +kernel)

private def box27686_3_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram554_right.bind (run row27686Orientation.signs 11 0x312021a7a2712130321032a721a7a2732173a3713210))).map Grid.toRows)
private def box27686_3_gram556_run0 : Option (Grid 12) := box27686_3_gram556_run0Rows.map Grid.ofRows
private theorem box27686_3_gram556_run0_eq : (box27686_3_gram554_right.bind (run row27686Orientation.signs 11 0x312021a7a2712130321032a721a7a2732173a3713210)) = box27686_3_gram556_run0 := by decide +kernel

private theorem box27686_3_gram556_run : box27686_3_gram554_right.bind (run row27686Orientation.signs 11 0x312021a7a2712130321032a721a7a2732173a3713210) = box27686_3_gram556_run0 :=
  box27686_3_gram556_run0_eq

def box27686_3_gram556 : Tree 12 := .close 11 0x312021a7a2712130321032a721a7a2732173a3713210
private theorem box27686_3_gram556_checked : box27686_3_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram554_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram556_run (by decide +kernel)

def box27686_3_gram554 : Tree 12 := .split 11 0x21a7a27121a7a271213032a721a787a175a1a371a271 3 7 (101533045174608) box27686_3_gram555 box27686_3_gram556
private theorem box27686_3_gram554_checked : box27686_3_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram554_run box27686_3_gram554_left_eq box27686_3_gram554_right_eq box27686_3_gram555_checked box27686_3_gram556_checked

def box27686_3_gram550 : Tree 12 := .split 10 0x21739143a07253713270a27375a1a37143717031 1 10 (98039955711042) box27686_3_gram551 box27686_3_gram554
private theorem box27686_3_gram550_checked : box27686_3_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram548_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram550_run box27686_3_gram550_left_eq box27686_3_gram550_right_eq box27686_3_gram551_checked box27686_3_gram554_checked

def box27686_3_gram548 : Tree 12 := .split 1 0x9230 1 7 (-27048756216819) box27686_3_gram549 box27686_3_gram550
private theorem box27686_3_gram548_checked : box27686_3_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram538_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram548_run box27686_3_gram548_left_eq box27686_3_gram548_right_eq box27686_3_gram549_checked box27686_3_gram550_checked

def box27686_3_gram538 : Tree 12 := .split 0 0x0 3 7 (95474591658269) box27686_3_gram539 box27686_3_gram548
theorem box27686_3_gram538_checked : box27686_3_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram522_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram538_run box27686_3_gram538_left_eq box27686_3_gram538_right_eq box27686_3_gram539_checked box27686_3_gram548_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
