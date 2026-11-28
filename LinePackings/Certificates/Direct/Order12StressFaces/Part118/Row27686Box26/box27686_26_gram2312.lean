module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram2312_run : box27686_26_gram2311_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2311_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2311_left

private def box27686_26_gram2312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2311_left 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2312_left : Option (Grid 12) := box27686_26_gram2312_leftRows.map Grid.ofRows
private theorem box27686_26_gram2312_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2311_left 0 0 1 10 (129547090978453) false = box27686_26_gram2312_left := by decide +kernel

private def box27686_26_gram2312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2311_left 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2312_right : Option (Grid 12) := box27686_26_gram2312_rightRows.map Grid.ofRows
private theorem box27686_26_gram2312_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2311_left 0 0 1 10 (129547090978453) true = box27686_26_gram2312_right := by decide +kernel

private def box27686_26_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2312_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_26_gram2313_run0 : Option (Grid 12) := box27686_26_gram2313_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2313_run0_eq : (box27686_26_gram2312_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_26_gram2313_run0 := by decide +kernel

private theorem box27686_26_gram2313_run : box27686_26_gram2312_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_26_gram2313_run0 :=
  box27686_26_gram2313_run0_eq

private def box27686_26_gram2313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2313_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2313_left : Option (Grid 12) := box27686_26_gram2313_leftRows.map Grid.ofRows
private theorem box27686_26_gram2313_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2313_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2313_left := by decide +kernel

private def box27686_26_gram2313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2313_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2313_right : Option (Grid 12) := box27686_26_gram2313_rightRows.map Grid.ofRows
private theorem box27686_26_gram2313_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2313_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2313_right := by decide +kernel

private def box27686_26_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2313_left.bind (run row27686Orientation.signs 26 0x9840847184a0807387a1819398408493a051503184a0984080735371a051403184a787a39143504375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2314_run0 : Option (Grid 12) := box27686_26_gram2314_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2314_run0_eq : (box27686_26_gram2313_left.bind (run row27686Orientation.signs 26 0x9840847184a0807387a1819398408493a051503184a0984080735371a051403184a787a39143504375a154a1a471a37143717031)) = box27686_26_gram2314_run0 := by decide +kernel

private theorem box27686_26_gram2314_run : box27686_26_gram2313_left.bind (run row27686Orientation.signs 26 0x9840847184a0807387a1819398408493a051503184a0984080735371a051403184a787a39143504375a154a1a471a37143717031) = box27686_26_gram2314_run0 :=
  box27686_26_gram2314_run0_eq

private def box27686_26_gram2314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2314_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2314_left : Option (Grid 12) := box27686_26_gram2314_leftRows.map Grid.ofRows
private theorem box27686_26_gram2314_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2314_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2314_left := by decide +kernel

private def box27686_26_gram2314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2314_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2314_right : Option (Grid 12) := box27686_26_gram2314_rightRows.map Grid.ofRows
private theorem box27686_26_gram2314_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2314_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2314_right := by decide +kernel

private def box27686_26_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2314_left.bind (run row27686Orientation.signs 32 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398b184b793819391739840b39891749783807387a181939173903198409174978387a1847187418193917397835273217387a14031327084938193914343717031))).map Grid.toRows)
private def box27686_26_gram2315_run0 : Option (Grid 12) := box27686_26_gram2315_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2315_run0_eq : (box27686_26_gram2314_left.bind (run row27686Orientation.signs 32 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398b184b793819391739840b39891749783807387a181939173903198409174978387a1847187418193917397835273217387a14031327084938193914343717031)) = box27686_26_gram2315_run0 := by decide +kernel

private def box27686_26_gram2315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2315_run0.bind (run row27686Orientation.signs 28 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398))).map Grid.toRows)
private def box27686_26_gram2315_run32 : Option (Grid 12) := box27686_26_gram2315_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2315_run32_eq : (box27686_26_gram2315_run0.bind (run row27686Orientation.signs 28 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398)) = box27686_26_gram2315_run32 := by decide +kernel

private theorem box27686_26_gram2315_run : box27686_26_gram2314_left.bind (run row27686Orientation.signs 60 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398b184b793819391739840b39891749783807387a181939173903198409174978387a1847187418193917397835273217387a14031327084938193914343717031) = box27686_26_gram2315_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398b184b793819391739840b39891749783807387a181939173903198409174978387a1847187418193917397835273217387a14031327084938193914343717031 box27686_26_gram2315_run0_eq (box27686_26_gram2315_run32_eq)

def box27686_26_gram2315 : Tree 12 := .close 60 0x52b6b281b571b198b18491749783b273827387a1b78184718741b398b198819391738471984091749783b183807387a1847187419031b398b184b793819391739840b39891749783807387a181939173903198409174978387a1847187418193917397835273217387a14031327084938193914343717031
private theorem box27686_26_gram2315_checked : box27686_26_gram2315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2314_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2315_run (by decide +kernel)

private def box27686_26_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2314_right.bind (run row27686Orientation.signs 32 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a18741917481939783917387a184718741917481939783917387a1819397839173874184a0978352732173807387a18741403184a0327084938193a07380739143a37143717031))).map Grid.toRows)
private def box27686_26_gram2316_run0 : Option (Grid 12) := box27686_26_gram2316_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2316_run0_eq : (box27686_26_gram2314_right.bind (run row27686Orientation.signs 32 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a18741917481939783917387a184718741917481939783917387a1819397839173874184a0978352732173807387a18741403184a0327084938193a07380739143a37143717031)) = box27686_26_gram2316_run0 := by decide +kernel

private def box27686_26_gram2316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2316_run0.bind (run row27686Orientation.signs 32 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a1874191748193))).map Grid.toRows)
private def box27686_26_gram2316_run32 : Option (Grid 12) := box27686_26_gram2316_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2316_run32_eq : (box27686_26_gram2316_run0.bind (run row27686Orientation.signs 32 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a1874191748193)) = box27686_26_gram2316_run32 := by decide +kernel

private def box27686_26_gram2316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2316_run32.bind (run row27686Orientation.signs 27 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783))).map Grid.toRows)
private def box27686_26_gram2316_run64 : Option (Grid 12) := box27686_26_gram2316_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2316_run64_eq : (box27686_26_gram2316_run32.bind (run row27686Orientation.signs 27 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783)) = box27686_26_gram2316_run64 := by decide +kernel

private theorem box27686_26_gram2316_run : box27686_26_gram2314_right.bind (run row27686Orientation.signs 91 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a18741917481939783917387a184718741917481939783917387a1819397839173874184a0978352732173807387a18741403184a0327084938193a07380739143a37143717031) = box27686_26_gram2316_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a18741917481939783917387a184718741917481939783917387a1819397839173874184a0978352732173807387a18741403184a0327084938193a07380739143a37143717031 box27686_26_gram2316_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a1874191748193 box27686_26_gram2316_run32_eq (box27686_26_gram2316_run64_eq))

def box27686_26_gram2316 : Tree 12 := .close 91 0x52b6b281b57182718731b198b1849174819397838273917387a1b7818471874184909840b198917481939783807387a1917481939783b183917387a18471874190319840b3989174b793819397839173807387a18471874190319840917481939783917387a1847191748193978387a18741917481939783917387a184718741917481939783917387a1819397839173874184a0978352732173807387a18741403184a0327084938193a07380739143a37143717031
private theorem box27686_26_gram2316_checked : box27686_26_gram2316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2314_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2316_run (by decide +kernel)

def box27686_26_gram2314 : Tree 12 := .split 26 0x9840847184a0807387a1819398408493a051503184a0984080735371a051403184a787a39143504375a154a1a471a37143717031 3 7 (73170009526101) box27686_26_gram2315 box27686_26_gram2316
private theorem box27686_26_gram2314_checked : box27686_26_gram2314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2313_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2314_run box27686_26_gram2314_left_eq box27686_26_gram2314_right_eq box27686_26_gram2315_checked box27686_26_gram2316_checked

private def box27686_26_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2313_right.bind (run row27686Orientation.signs 19 0x81939840807376539143637253414031327084a743a787a387a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2317_run0 : Option (Grid 12) := box27686_26_gram2317_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2317_run0_eq : (box27686_26_gram2313_right.bind (run row27686Orientation.signs 19 0x81939840807376539143637253414031327084a743a787a387a175a154a1a471a37143717031)) = box27686_26_gram2317_run0 := by decide +kernel

private theorem box27686_26_gram2317_run : box27686_26_gram2313_right.bind (run row27686Orientation.signs 19 0x81939840807376539143637253414031327084a743a787a387a175a154a1a471a37143717031) = box27686_26_gram2317_run0 :=
  box27686_26_gram2317_run0_eq

private def box27686_26_gram2317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2317_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2317_left : Option (Grid 12) := box27686_26_gram2317_leftRows.map Grid.ofRows
private theorem box27686_26_gram2317_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2317_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2317_left := by decide +kernel

private def box27686_26_gram2317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2317_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2317_right : Option (Grid 12) := box27686_26_gram2317_rightRows.map Grid.ofRows
private theorem box27686_26_gram2317_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2317_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2317_right := by decide +kernel

private def box27686_26_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2317_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a5849381939783a273827321738073a653765398439043635284719731403184a03270984087a3849381935273a073807391436372a07287a1a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2318_run0 : Option (Grid 12) := box27686_26_gram2318_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2318_run0_eq : (box27686_26_gram2317_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a5849381939783a273827321738073a653765398439043635284719731403184a03270984087a3849381935273a073807391436372a07287a1a3715371437170313270)) = box27686_26_gram2318_run0 := by decide +kernel

private def box27686_26_gram2318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2318_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a58493))).map Grid.toRows)
private def box27686_26_gram2318_run32 : Option (Grid 12) := box27686_26_gram2318_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2318_run32_eq : (box27686_26_gram2318_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a58493)) = box27686_26_gram2318_run32 := by decide +kernel

private theorem box27686_26_gram2318_run : box27686_26_gram2317_left.bind (run row27686Orientation.signs 51 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a5849381939783a273827321738073a653765398439043635284719731403184a03270984087a3849381935273a073807391436372a07287a1a3715371437170313270) = box27686_26_gram2318_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a5849381939783a273827321738073a653765398439043635284719731403184a03270984087a3849381935273a073807391436372a07287a1a3715371437170313270 box27686_26_gram2318_run0_eq (box27686_26_gram2318_run32_eq)

def box27686_26_gram2318 : Tree 12 := .close 51 0x98b696718621762186b996b86175967186217621984061a58471a62161a587a1a62161a5849381939783a273827321738073a653765398439043635284719731403184a03270984087a3849381935273a073807391436372a07287a1a3715371437170313270
private theorem box27686_26_gram2318_checked : box27686_26_gram2318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2317_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2318_run (by decide +kernel)

private def box27686_26_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2317_right.bind (run row27686Orientation.signs 22 0x6352984081935273217391436372847184a03270984084a743a787a38493a07380737653a072a37153717031))).map Grid.toRows)
private def box27686_26_gram2319_run0 : Option (Grid 12) := box27686_26_gram2319_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2319_run0_eq : (box27686_26_gram2317_right.bind (run row27686Orientation.signs 22 0x6352984081935273217391436372847184a03270984084a743a787a38493a07380737653a072a37153717031)) = box27686_26_gram2319_run0 := by decide +kernel

private theorem box27686_26_gram2319_run : box27686_26_gram2317_right.bind (run row27686Orientation.signs 22 0x6352984081935273217391436372847184a03270984084a743a787a38493a07380737653a072a37153717031) = box27686_26_gram2319_run0 :=
  box27686_26_gram2319_run0_eq

private def box27686_26_gram2319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2319_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2319_left : Option (Grid 12) := box27686_26_gram2319_leftRows.map Grid.ofRows
private theorem box27686_26_gram2319_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2319_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2319_left := by decide +kernel

private def box27686_26_gram2319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2319_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2319_right : Option (Grid 12) := box27686_26_gram2319_rightRows.map Grid.ofRows
private theorem box27686_26_gram2319_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2319_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2319_right := by decide +kernel

private def box27686_26_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2319_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978396719571954197318621762196b861a5a6539143635253718621984043a761a5827352738073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2320_run0 : Option (Grid 12) := box27686_26_gram2320_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2320_run0_eq : (box27686_26_gram2319_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978396719571954197318621762196b861a5a6539143635253718621984043a761a5827352738073a653765387a175a184a154a1a471a371)) = box27686_26_gram2320_run0 := by decide +kernel

private def box27686_26_gram2320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2320_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_26_gram2320_run32 : Option (Grid 12) := box27686_26_gram2320_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2320_run32_eq : (box27686_26_gram2320_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_26_gram2320_run32 := by decide +kernel

private theorem box27686_26_gram2320_run : box27686_26_gram2319_left.bind (run row27686Orientation.signs 34 0x63b996b8b39898b696756375978396719571954197318621762196b861a5a6539143635253718621984043a761a5827352738073a653765387a175a184a154a1a471a371) = box27686_26_gram2320_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b696756375978396719571954197318621762196b861a5a6539143635253718621984043a761a5827352738073a653765387a175a184a154a1a471a371 box27686_26_gram2320_run0_eq (box27686_26_gram2320_run32_eq)

def box27686_26_gram2320 : Tree 12 := .close 34 0x63b996b8b39898b696756375978396719571954197318621762196b861a5a6539143635253718621984043a761a5827352738073a653765387a175a184a154a1a471a371
private theorem box27686_26_gram2320_checked : box27686_26_gram2320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2319_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2320_run (by decide +kernel)

private def box27686_26_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2319_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a184a196719571954197318621762196b861a598a38193a65376539143635253718621a94043a761a5a98382735273a073a65387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2321_run0 : Option (Grid 12) := box27686_26_gram2321_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2321_run0_eq : (box27686_26_gram2319_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a184a196719571954197318621762196b861a598a38193a65376539143635253718621a94043a761a5a98382735273a073a65387a175a154a182a1a471a371)) = box27686_26_gram2321_run0 := by decide +kernel

private def box27686_26_gram2321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2321_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597839843))).map Grid.toRows)
private def box27686_26_gram2321_run32 : Option (Grid 12) := box27686_26_gram2321_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2321_run32_eq : (box27686_26_gram2321_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597839843)) = box27686_26_gram2321_run32 := by decide +kernel

private theorem box27686_26_gram2321_run : box27686_26_gram2319_right.bind (run row27686Orientation.signs 38 0x86b996b898b696759783984387a184a196719571954197318621762196b861a598a38193a65376539143635253718621a94043a761a5a98382735273a073a65387a175a154a182a1a471a371) = box27686_26_gram2321_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696759783984387a184a196719571954197318621762196b861a598a38193a65376539143635253718621a94043a761a5a98382735273a073a65387a175a154a182a1a471a371 box27686_26_gram2321_run0_eq (box27686_26_gram2321_run32_eq)

def box27686_26_gram2321 : Tree 12 := .close 38 0x86b996b898b696759783984387a184a196719571954197318621762196b861a598a38193a65376539143635253718621a94043a761a5a98382735273a073a65387a175a154a182a1a471a371
private theorem box27686_26_gram2321_checked : box27686_26_gram2321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2319_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2321_run (by decide +kernel)

def box27686_26_gram2319 : Tree 12 := .split 22 0x6352984081935273217391436372847184a03270984084a743a787a38493a07380737653a072a37153717031 1 10 (123887935485335) box27686_26_gram2320 box27686_26_gram2321
private theorem box27686_26_gram2319_checked : box27686_26_gram2319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2317_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2319_run box27686_26_gram2319_left_eq box27686_26_gram2319_right_eq box27686_26_gram2320_checked box27686_26_gram2321_checked

def box27686_26_gram2317 : Tree 12 := .split 19 0x81939840807376539143637253414031327084a743a787a387a175a154a1a471a37143717031 3 7 (73170009526101) box27686_26_gram2318 box27686_26_gram2319
private theorem box27686_26_gram2317_checked : box27686_26_gram2317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2313_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2317_run box27686_26_gram2317_left_eq box27686_26_gram2317_right_eq box27686_26_gram2318_checked box27686_26_gram2319_checked

def box27686_26_gram2313 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-61474421511911) box27686_26_gram2314 box27686_26_gram2317
private theorem box27686_26_gram2313_checked : box27686_26_gram2313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2312_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2313_run box27686_26_gram2313_left_eq box27686_26_gram2313_right_eq box27686_26_gram2314_checked box27686_26_gram2317_checked

private def box27686_26_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2312_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_26_gram2322_run0 : Option (Grid 12) := box27686_26_gram2322_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2322_run0_eq : (box27686_26_gram2312_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_26_gram2322_run0 := by decide +kernel

private theorem box27686_26_gram2322_run : box27686_26_gram2312_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_26_gram2322_run0 :=
  box27686_26_gram2322_run0_eq

private def box27686_26_gram2322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2322_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2322_left : Option (Grid 12) := box27686_26_gram2322_leftRows.map Grid.ofRows
private theorem box27686_26_gram2322_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2322_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2322_left := by decide +kernel

private def box27686_26_gram2322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2322_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2322_right : Option (Grid 12) := box27686_26_gram2322_rightRows.map Grid.ofRows
private theorem box27686_26_gram2322_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2322_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2322_right := by decide +kernel

private def box27686_26_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2322_left.bind (run row27686Orientation.signs 6 0xa0519731507375a1a4717031))).map Grid.toRows)
private def box27686_26_gram2323_run0 : Option (Grid 12) := box27686_26_gram2323_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2323_run0_eq : (box27686_26_gram2322_left.bind (run row27686Orientation.signs 6 0xa0519731507375a1a4717031)) = box27686_26_gram2323_run0 := by decide +kernel

private theorem box27686_26_gram2323_run : box27686_26_gram2322_left.bind (run row27686Orientation.signs 6 0xa0519731507375a1a4717031) = box27686_26_gram2323_run0 :=
  box27686_26_gram2323_run0_eq

private def box27686_26_gram2323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2323_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2323_left : Option (Grid 12) := box27686_26_gram2323_leftRows.map Grid.ofRows
private theorem box27686_26_gram2323_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2323_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2323_left := by decide +kernel

private def box27686_26_gram2323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2323_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2323_right : Option (Grid 12) := box27686_26_gram2323_rightRows.map Grid.ofRows
private theorem box27686_26_gram2323_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2323_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2323_right := by decide +kernel

private def box27686_26_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2323_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621984061a58471a62161a581939873a6536352984097408493a27352732173807391439043637240313270984084a743a787a380a376536372a371537170313270))).map Grid.toRows)
private def box27686_26_gram2324_run0 : Option (Grid 12) := box27686_26_gram2324_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2324_run0_eq : (box27686_26_gram2323_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621984061a58471a62161a581939873a6536352984097408493a27352732173807391439043637240313270984084a743a787a380a376536372a371537170313270)) = box27686_26_gram2324_run0 := by decide +kernel

private def box27686_26_gram2324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2324_run0.bind (run row27686Orientation.signs 22 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621))).map Grid.toRows)
private def box27686_26_gram2324_run32 : Option (Grid 12) := box27686_26_gram2324_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2324_run32_eq : (box27686_26_gram2324_run0.bind (run row27686Orientation.signs 22 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621)) = box27686_26_gram2324_run32 := by decide +kernel

private theorem box27686_26_gram2324_run : box27686_26_gram2323_left.bind (run row27686Orientation.signs 54 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621984061a58471a62161a581939873a6536352984097408493a27352732173807391439043637240313270984084a743a787a380a376536372a371537170313270) = box27686_26_gram2324_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621984061a58471a62161a581939873a6536352984097408493a27352732173807391439043637240313270984084a743a787a380a376536372a371537170313270 box27686_26_gram2324_run0_eq (box27686_26_gram2324_run32_eq)

def box27686_26_gram2324 : Tree 12 := .close 54 0x86b996b898b6967186217621984096b861a576a28471a6218621984061a58273807387a1a62161a58193a621984061a58471a62161a581939873a6536352984097408493a27352732173807391439043637240313270984084a743a787a380a376536372a371537170313270
private theorem box27686_26_gram2324_checked : box27686_26_gram2324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2323_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2324_run (by decide +kernel)

private def box27686_26_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2323_right.bind (run row27686Orientation.signs 22 0x81939843637298a084a032a0a94084932173807391439043a05150314031327043a787a3a371637153717031))).map Grid.toRows)
private def box27686_26_gram2325_run0 : Option (Grid 12) := box27686_26_gram2325_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2325_run0_eq : (box27686_26_gram2323_right.bind (run row27686Orientation.signs 22 0x81939843637298a084a032a0a94084932173807391439043a05150314031327043a787a3a371637153717031)) = box27686_26_gram2325_run0 := by decide +kernel

private theorem box27686_26_gram2325_run : box27686_26_gram2323_right.bind (run row27686Orientation.signs 22 0x81939843637298a084a032a0a94084932173807391439043a05150314031327043a787a3a371637153717031) = box27686_26_gram2325_run0 :=
  box27686_26_gram2325_run0_eq

private def box27686_26_gram2325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2325_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2325_left : Option (Grid 12) := box27686_26_gram2325_leftRows.map Grid.ofRows
private theorem box27686_26_gram2325_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2325_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2325_left := by decide +kernel

private def box27686_26_gram2325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2325_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2325_right : Option (Grid 12) := box27686_26_gram2325_rightRows.map Grid.ofRows
private theorem box27686_26_gram2325_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2325_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2325_right := by decide +kernel

private def box27686_26_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2325_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839571862176219840974086b961a596a384938073a6537653914390436352537132a0a94043a7a67582735273984387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2326_run0 : Option (Grid 12) := box27686_26_gram2326_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2326_run0_eq : (box27686_26_gram2325_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839571862176219840974086b961a596a384938073a6537653914390436352537132a0a94043a7a67582735273984387a175a184a182a1a471a371a051)) = box27686_26_gram2326_run0 := by decide +kernel

private def box27686_26_gram2326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2326_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_26_gram2326_run32 : Option (Grid 12) := box27686_26_gram2326_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2326_run32_eq : (box27686_26_gram2326_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_26_gram2326_run32 := by decide +kernel

private theorem box27686_26_gram2326_run : box27686_26_gram2325_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b69675637597839571862176219840974086b961a596a384938073a6537653914390436352537132a0a94043a7a67582735273984387a175a184a182a1a471a371a051) = box27686_26_gram2326_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69675637597839571862176219840974086b961a596a384938073a6537653914390436352537132a0a94043a7a67582735273984387a175a184a182a1a471a371a051 box27686_26_gram2326_run0_eq (box27686_26_gram2326_run32_eq)

def box27686_26_gram2326 : Tree 12 := .close 37 0x63b996b8b39898b69675637597839571862176219840974086b961a596a384938073a6537653914390436352537132a0a94043a7a67582735273984387a175a184a182a1a471a371a051
private theorem box27686_26_gram2326_checked : box27686_26_gram2326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2325_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2326_run (by decide +kernel)

private def box27686_26_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2325_right.bind (run row27686Orientation.signs 31 0x86b996b898b696759783984387a184a1957186217621974061a581938273a65376539843914363525371403132a043a75273a07387a175a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2327_run0 : Option (Grid 12) := box27686_26_gram2327_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2327_run0_eq : (box27686_26_gram2325_right.bind (run row27686Orientation.signs 31 0x86b996b898b696759783984387a184a1957186217621974061a581938273a65376539843914363525371403132a043a75273a07387a175a182a1a471a371)) = box27686_26_gram2327_run0 := by decide +kernel

private theorem box27686_26_gram2327_run : box27686_26_gram2325_right.bind (run row27686Orientation.signs 31 0x86b996b898b696759783984387a184a1957186217621974061a581938273a65376539843914363525371403132a043a75273a07387a175a182a1a471a371) = box27686_26_gram2327_run0 :=
  box27686_26_gram2327_run0_eq

def box27686_26_gram2327 : Tree 12 := .close 31 0x86b996b898b696759783984387a184a1957186217621974061a581938273a65376539843914363525371403132a043a75273a07387a175a182a1a471a371
private theorem box27686_26_gram2327_checked : box27686_26_gram2327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2325_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2327_run (by decide +kernel)

def box27686_26_gram2325 : Tree 12 := .split 22 0x81939843637298a084a032a0a94084932173807391439043a05150314031327043a787a3a371637153717031 1 10 (135206246471571) box27686_26_gram2326 box27686_26_gram2327
private theorem box27686_26_gram2325_checked : box27686_26_gram2325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2323_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2325_run box27686_26_gram2325_left_eq box27686_26_gram2325_right_eq box27686_26_gram2326_checked box27686_26_gram2327_checked

def box27686_26_gram2323 : Tree 12 := .split 6 0xa0519731507375a1a4717031 3 7 (73170009526101) box27686_26_gram2324 box27686_26_gram2325
private theorem box27686_26_gram2323_checked : box27686_26_gram2323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2322_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2323_run box27686_26_gram2323_left_eq box27686_26_gram2323_right_eq box27686_26_gram2324_checked box27686_26_gram2325_checked

private def box27686_26_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2322_right.bind (run row27686Orientation.signs 9 0x76a2a273327043a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2328_run0 : Option (Grid 12) := box27686_26_gram2328_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2328_run0_eq : (box27686_26_gram2322_right.bind (run row27686Orientation.signs 9 0x76a2a273327043a7507375a1a471a3717031)) = box27686_26_gram2328_run0 := by decide +kernel

private theorem box27686_26_gram2328_run : box27686_26_gram2322_right.bind (run row27686Orientation.signs 9 0x76a2a273327043a7507375a1a471a3717031) = box27686_26_gram2328_run0 :=
  box27686_26_gram2328_run0_eq

private def box27686_26_gram2328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2328_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2328_left : Option (Grid 12) := box27686_26_gram2328_leftRows.map Grid.ofRows
private theorem box27686_26_gram2328_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2328_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2328_left := by decide +kernel

private def box27686_26_gram2328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2328_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2328_right : Option (Grid 12) := box27686_26_gram2328_rightRows.map Grid.ofRows
private theorem box27686_26_gram2328_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2328_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2328_right := by decide +kernel

private def box27686_26_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2328_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a5849381938073765387a195719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2329_run0 : Option (Grid 12) := box27686_26_gram2329_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2329_run0_eq : (box27686_26_gram2328_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a5849381938073765387a195719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031)) = box27686_26_gram2329_run0 := by decide +kernel

private def box27686_26_gram2329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2329_run0.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a584938193))).map Grid.toRows)
private def box27686_26_gram2329_run32 : Option (Grid 12) := box27686_26_gram2329_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2329_run32_eq : (box27686_26_gram2329_run0.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a584938193)) = box27686_26_gram2329_run32 := by decide +kernel

private theorem box27686_26_gram2329_run : box27686_26_gram2328_left.bind (run row27686Orientation.signs 55 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a5849381938073765387a195719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031) = box27686_26_gram2329_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a5849381938073765387a195719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031 box27686_26_gram2329_run0_eq (box27686_26_gram2329_run32_eq)

def box27686_26_gram2329 : Tree 12 := .close 55 0x70627681608186b996b898b661758193967186217621984086b9967561758193967184717621984061a5849381938073765387a195719731a62198a084a0a94061a58493a273827321738073a653914390436352a05150314031327043a787a352736372a072a371537143717031
private theorem box27686_26_gram2329_checked : box27686_26_gram2329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2328_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2329_run (by decide +kernel)

private def box27686_26_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2328_right.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a061a58493819395719731a62198a0a94061a5a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2330_run0 : Option (Grid 12) := box27686_26_gram2330_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2330_run0_eq : (box27686_26_gram2328_right.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a061a58493819395719731a62198a0a94061a5a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270)) = box27686_26_gram2330_run0 := by decide +kernel

private def box27686_26_gram2330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2330_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a0))).map Grid.toRows)
private def box27686_26_gram2330_run32 : Option (Grid 12) := box27686_26_gram2330_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2330_run32_eq : (box27686_26_gram2330_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a0)) = box27686_26_gram2330_run32 := by decide +kernel

private theorem box27686_26_gram2330_run : box27686_26_gram2328_right.bind (run row27686Orientation.signs 51 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a061a58493819395719731a62198a0a94061a5a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270) = box27686_26_gram2330_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a061a58493819395719731a62198a0a94061a5a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270 box27686_26_gram2330_run0_eq (box27686_26_gram2330_run32_eq)

def box27686_26_gram2330 : Tree 12 := .close 51 0x862186b996b898b66175967182618621762186b99675617596717621984061a58471a62184a061a58493819395719731a62198a0a94061a5a273827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270
private theorem box27686_26_gram2330_checked : box27686_26_gram2330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2328_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2330_run (by decide +kernel)

def box27686_26_gram2328 : Tree 12 := .split 9 0x76a2a273327043a7507375a1a471a3717031 3 7 (73170009526101) box27686_26_gram2329 box27686_26_gram2330
private theorem box27686_26_gram2328_checked : box27686_26_gram2328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2322_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2328_run box27686_26_gram2328_left_eq box27686_26_gram2328_right_eq box27686_26_gram2329_checked box27686_26_gram2330_checked

def box27686_26_gram2322 : Tree 12 := .split 1 0x82a1 1 7 (-61474421511911) box27686_26_gram2323 box27686_26_gram2328
private theorem box27686_26_gram2322_checked : box27686_26_gram2322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2312_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2322_run box27686_26_gram2322_left_eq box27686_26_gram2322_right_eq box27686_26_gram2323_checked box27686_26_gram2328_checked

def box27686_26_gram2312 : Tree 12 := .split 0 0x0 1 10 (129547090978453) box27686_26_gram2313 box27686_26_gram2322
theorem box27686_26_gram2312_checked : box27686_26_gram2312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2311_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2312_run box27686_26_gram2312_left_eq box27686_26_gram2312_right_eq box27686_26_gram2313_checked box27686_26_gram2322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
