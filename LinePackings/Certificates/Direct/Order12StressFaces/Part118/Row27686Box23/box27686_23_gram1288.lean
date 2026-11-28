module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1287_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_23_gram1288_run0 : Option (Grid 12) := box27686_23_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1288_run0_eq : (box27686_23_gram1287_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_23_gram1288_run0 := by decide +kernel

private theorem box27686_23_gram1288_run : box27686_23_gram1287_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_23_gram1288_run0 :=
  box27686_23_gram1288_run0_eq

private def box27686_23_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1288_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1288_left : Option (Grid 12) := box27686_23_gram1288_leftRows.map Grid.ofRows
private theorem box27686_23_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1288_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1288_left := by decide +kernel

private def box27686_23_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1288_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1288_right : Option (Grid 12) := box27686_23_gram1288_rightRows.map Grid.ofRows
private theorem box27686_23_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1288_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1288_right := by decide +kernel

private def box27686_23_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1288_left.bind (run row27686Orientation.signs 32 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a191749783817387a1819391749783817387a1819391749783817387a1819340319174849397838473a27343713270983043a78073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1289_run0 : Option (Grid 12) := box27686_23_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1289_run0_eq : (box27686_23_gram1288_left.bind (run row27686Orientation.signs 32 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a191749783817387a1819391749783817387a1819391749783817387a1819340319174849397838473a27343713270983043a78073914387a1a471a37143717031)) = box27686_23_gram1289_run0 := by decide +kernel

private def box27686_23_gram1289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1289_run0.bind (run row27686Orientation.signs 23 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a1))).map Grid.toRows)
private def box27686_23_gram1289_run32 : Option (Grid 12) := box27686_23_gram1289_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1289_run32_eq : (box27686_23_gram1289_run0.bind (run row27686Orientation.signs 23 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a1)) = box27686_23_gram1289_run32 := by decide +kernel

private theorem box27686_23_gram1289_run : box27686_23_gram1288_left.bind (run row27686Orientation.signs 55 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a191749783817387a1819391749783817387a1819391749783817387a1819340319174849397838473a27343713270983043a78073914387a1a471a37143717031) = box27686_23_gram1289_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a191749783817387a1819391749783817387a1819391749783817387a1819340319174849397838473a27343713270983043a78073914387a1a471a37143717031 box27686_23_gram1289_run0_eq (box27686_23_gram1289_run32_eq)

private def box27686_23_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1289_run32 0 0 1 10 (82972851789725) false).map Grid.toRows)
private def box27686_23_gram1289_left : Option (Grid 12) := box27686_23_gram1289_leftRows.map Grid.ofRows
private theorem box27686_23_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1289_run32 0 0 1 10 (82972851789725) false = box27686_23_gram1289_left := by decide +kernel

private def box27686_23_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1289_run32 0 0 1 10 (82972851789725) true).map Grid.toRows)
private def box27686_23_gram1289_right : Option (Grid 12) := box27686_23_gram1289_rightRows.map Grid.ofRows
private theorem box27686_23_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1289_run32 0 0 1 10 (82972851789725) true = box27686_23_gram1289_right := by decide +kernel

private def box27686_23_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1289_left.bind (run row27686Orientation.signs 32 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b19791748193978391838173807387a1b781a08140818471973190318490b180a9409840b098b0849174b1938193a983b783978391838173a0738073984387a184a1a471))).map Grid.toRows)
private def box27686_23_gram1290_run0 : Option (Grid 12) := box27686_23_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1290_run0_eq : (box27686_23_gram1289_left.bind (run row27686Orientation.signs 32 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b19791748193978391838173807387a1b781a08140818471973190318490b180a9409840b098b0849174b1938193a983b783978391838173a0738073984387a184a1a471)) = box27686_23_gram1290_run0 := by decide +kernel

private def box27686_23_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1290_run0.bind (run row27686Orientation.signs 32 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b1979174))).map Grid.toRows)
private def box27686_23_gram1290_run32 : Option (Grid 12) := box27686_23_gram1290_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1290_run32_eq : (box27686_23_gram1290_run0.bind (run row27686Orientation.signs 32 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b1979174)) = box27686_23_gram1290_run32 := by decide +kernel

private def box27686_23_gram1290_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1290_run32.bind (run row27686Orientation.signs 5 0x84b0b490b0988073b072))).map Grid.toRows)
private def box27686_23_gram1290_run64 : Option (Grid 12) := box27686_23_gram1290_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1290_run64_eq : (box27686_23_gram1290_run32.bind (run row27686Orientation.signs 5 0x84b0b490b0988073b072)) = box27686_23_gram1290_run64 := by decide +kernel

private theorem box27686_23_gram1290_run : box27686_23_gram1289_left.bind (run row27686Orientation.signs 69 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b19791748193978391838173807387a1b781a08140818471973190318490b180a9409840b098b0849174b1938193a983b783978391838173a0738073984387a184a1a471) = box27686_23_gram1290_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b19791748193978391838173807387a1b781a08140818471973190318490b180a9409840b098b0849174b1938193a983b783978391838173a0738073984387a184a1a471 box27686_23_gram1290_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b1979174 box27686_23_gram1290_run32_eq (box27686_23_gram1290_run64_eq))

def box27686_23_gram1290 : Tree 12 := .close 69 0x84b0b490b0988073b07287a1b7817081408184718741903184909840b198b297b19791748193978391838173807387a1b7814081847197318731903192a08490b1809840b098b19791748193978391838173807387a1b781a08140818471973190318490b180a9409840b098b0849174b1938193a983b783978391838173a0738073984387a184a1a471
private theorem box27686_23_gram1290_checked : box27686_23_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1289_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1290_run (by decide +kernel)

private def box27686_23_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1289_right.bind (run row27686Orientation.signs 32 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781b1979174978387a1b7819731b1848193b183b3989174b79397839173817387a184909840b39881938471547198409174a98397838173a073807387a175a184a1))).map Grid.toRows)
private def box27686_23_gram1291_run0 : Option (Grid 12) := box27686_23_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1291_run0_eq : (box27686_23_gram1289_right.bind (run row27686Orientation.signs 32 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781b1979174978387a1b7819731b1848193b183b3989174b79397839173817387a184909840b39881938471547198409174a98397838173a073807387a175a184a1)) = box27686_23_gram1291_run0 := by decide +kernel

private def box27686_23_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1291_run0.bind (run row27686Orientation.signs 32 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781))).map Grid.toRows)
private def box27686_23_gram1291_run32 : Option (Grid 12) := box27686_23_gram1291_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1291_run32_eq : (box27686_23_gram1291_run0.bind (run row27686Orientation.signs 32 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781)) = box27686_23_gram1291_run32 := by decide +kernel

private def box27686_23_gram1291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1291_run32.bind (run row27686Orientation.signs 9 0xb198b1849174819397838173807387a14081))).map Grid.toRows)
private def box27686_23_gram1291_run64 : Option (Grid 12) := box27686_23_gram1291_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1291_run64_eq : (box27686_23_gram1291_run32.bind (run row27686Orientation.signs 9 0xb198b1849174819397838173807387a14081)) = box27686_23_gram1291_run64 := by decide +kernel

private theorem box27686_23_gram1291_run : box27686_23_gram1289_right.bind (run row27686Orientation.signs 73 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781b1979174978387a1b7819731b1848193b183b3989174b79397839173817387a184909840b39881938471547198409174a98397838173a073807387a175a184a1) = box27686_23_gram1291_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781b1979174978387a1b7819731b1848193b183b3989174b79397839173817387a184909840b39881938471547198409174a98397838173a073807387a175a184a1 box27686_23_gram1291_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781 box27686_23_gram1291_run32_eq (box27686_23_gram1291_run64_eq))

private def box27686_23_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1291_run64 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1291_left : Option (Grid 12) := box27686_23_gram1291_leftRows.map Grid.ofRows
private theorem box27686_23_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1291_run64 0 0 3 7 (95777438773705) false = box27686_23_gram1291_left := by decide +kernel

private def box27686_23_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1291_run64 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1291_right : Option (Grid 12) := box27686_23_gram1291_rightRows.map Grid.ofRows
private theorem box27686_23_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1291_run64 0 0 3 7 (95777438773705) true = box27686_23_gram1291_right := by decide +kernel

private def box27686_23_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1291_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182718731b198b597b297b1979174819397838273527391738173217387a1b781957195415341973192a03270a9409840b198b19791748193978391838173807387a1b78140818471537143719731703184909840))).map Grid.toRows)
private def box27686_23_gram1292_run0 : Option (Grid 12) := box27686_23_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1292_run0_eq : (box27686_23_gram1291_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182718731b198b597b297b1979174819397838273527391738173217387a1b781957195415341973192a03270a9409840b198b19791748193978391838173807387a1b78140818471537143719731703184909840)) = box27686_23_gram1292_run0 := by decide +kernel

private def box27686_23_gram1292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1292_run0.bind (run row27686Orientation.signs 14 0x52b6b265b562b28182718731b198b597b297b1979174819397838273))).map Grid.toRows)
private def box27686_23_gram1292_run32 : Option (Grid 12) := box27686_23_gram1292_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1292_run32_eq : (box27686_23_gram1292_run0.bind (run row27686Orientation.signs 14 0x52b6b265b562b28182718731b198b597b297b1979174819397838273)) = box27686_23_gram1292_run32 := by decide +kernel

private theorem box27686_23_gram1292_run : box27686_23_gram1291_left.bind (run row27686Orientation.signs 46 0x52b6b265b562b28182718731b198b597b297b1979174819397838273527391738173217387a1b781957195415341973192a03270a9409840b198b19791748193978391838173807387a1b78140818471537143719731703184909840) = box27686_23_gram1292_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b562b28182718731b198b597b297b1979174819397838273527391738173217387a1b781957195415341973192a03270a9409840b198b19791748193978391838173807387a1b78140818471537143719731703184909840 box27686_23_gram1292_run0_eq (box27686_23_gram1292_run32_eq)

def box27686_23_gram1292 : Tree 12 := .close 46 0x52b6b265b562b28182718731b198b597b297b1979174819397838273527391738173217387a1b781957195415341973192a03270a9409840b198b19791748193978391838173807387a1b78140818471537143719731703184909840
private theorem box27686_23_gram1292_checked : box27686_23_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1291_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1292_run (by decide +kernel)

private def box27686_23_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1291_right.bind (run row27686Orientation.signs 32 0xb265b253b562b281b398b597b19752b6b781b28195719541973182a021a032709840b198b597b297b1979174819397839183a2738273527381732173a073807387a1b781a3715371954197318731703192a0a940))).map Grid.toRows)
private def box27686_23_gram1293_run0 : Option (Grid 12) := box27686_23_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1293_run0_eq : (box27686_23_gram1291_right.bind (run row27686Orientation.signs 32 0xb265b253b562b281b398b597b19752b6b781b28195719541973182a021a032709840b198b597b297b1979174819397839183a2738273527381732173a073807387a1b781a3715371954197318731703192a0a940)) = box27686_23_gram1293_run0 := by decide +kernel

private def box27686_23_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1293_run0.bind (run row27686Orientation.signs 10 0xb265b253b562b281b398b597b19752b6b781b281))).map Grid.toRows)
private def box27686_23_gram1293_run32 : Option (Grid 12) := box27686_23_gram1293_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1293_run32_eq : (box27686_23_gram1293_run0.bind (run row27686Orientation.signs 10 0xb265b253b562b281b398b597b19752b6b781b281)) = box27686_23_gram1293_run32 := by decide +kernel

private theorem box27686_23_gram1293_run : box27686_23_gram1291_right.bind (run row27686Orientation.signs 42 0xb265b253b562b281b398b597b19752b6b781b28195719541973182a021a032709840b198b597b297b1979174819397839183a2738273527381732173a073807387a1b781a3715371954197318731703192a0a940) = box27686_23_gram1293_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb265b253b562b281b398b597b19752b6b781b28195719541973182a021a032709840b198b597b297b1979174819397839183a2738273527381732173a073807387a1b781a3715371954197318731703192a0a940 box27686_23_gram1293_run0_eq (box27686_23_gram1293_run32_eq)

def box27686_23_gram1293 : Tree 12 := .close 42 0xb265b253b562b281b398b597b19752b6b781b28195719541973182a021a032709840b198b597b297b1979174819397839183a2738273527381732173a073807387a1b781a3715371954197318731703192a0a940
private theorem box27686_23_gram1293_checked : box27686_23_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1291_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1293_run (by decide +kernel)

def box27686_23_gram1291 : Tree 12 := .split 73 0xb198b1849174819397838173807387a1408184718490984091748193978391738173807387a1a081408184719174819397838173807387a191749783817387a1819391749783817387a1b19781938173b781b1979174978387a1b7819731b1848193b183b3989174b79397839173817387a184909840b39881938471547198409174a98397838173a073807387a175a184a1 3 7 (95777438773705) box27686_23_gram1292 box27686_23_gram1293
private theorem box27686_23_gram1291_checked : box27686_23_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1289_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1291_run box27686_23_gram1291_left_eq box27686_23_gram1291_right_eq box27686_23_gram1292_checked box27686_23_gram1293_checked

def box27686_23_gram1289 : Tree 12 := .split 55 0x917481939783b083817387a1b39891748193978387a198409174819397838173807387a184a191748193978387a191749783817387a1819391749783817387a1819391749783817387a1819340319174849397838473a27343713270983043a78073914387a1a471a37143717031 1 10 (82972851789725) box27686_23_gram1290 box27686_23_gram1291
private theorem box27686_23_gram1289_checked : box27686_23_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1288_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1289_run box27686_23_gram1289_left_eq box27686_23_gram1289_right_eq box27686_23_gram1290_checked box27686_23_gram1291_checked

private def box27686_23_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1288_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_23_gram1294_run0 : Option (Grid 12) := box27686_23_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1294_run0_eq : (box27686_23_gram1288_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_23_gram1294_run0 := by decide +kernel

private theorem box27686_23_gram1294_run : box27686_23_gram1288_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_23_gram1294_run0 :=
  box27686_23_gram1294_run0_eq

private def box27686_23_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1294_run0 0 0 1 10 (82972851789725) false).map Grid.toRows)
private def box27686_23_gram1294_left : Option (Grid 12) := box27686_23_gram1294_leftRows.map Grid.ofRows
private theorem box27686_23_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1294_run0 0 0 1 10 (82972851789725) false = box27686_23_gram1294_left := by decide +kernel

private def box27686_23_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1294_run0 0 0 1 10 (82972851789725) true).map Grid.toRows)
private def box27686_23_gram1294_right : Option (Grid 12) := box27686_23_gram1294_rightRows.map Grid.ofRows
private theorem box27686_23_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1294_run0 0 0 1 10 (82972851789725) true = box27686_23_gram1294_right := by decide +kernel

private def box27686_23_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1294_left.bind (run row27686Orientation.signs 5 0x765363727653637275a1))).map Grid.toRows)
private def box27686_23_gram1295_run0 : Option (Grid 12) := box27686_23_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1295_run0_eq : (box27686_23_gram1294_left.bind (run row27686Orientation.signs 5 0x765363727653637275a1)) = box27686_23_gram1295_run0 := by decide +kernel

private theorem box27686_23_gram1295_run : box27686_23_gram1294_left.bind (run row27686Orientation.signs 5 0x765363727653637275a1) = box27686_23_gram1295_run0 :=
  box27686_23_gram1295_run0_eq

private def box27686_23_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1295_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1295_left : Option (Grid 12) := box27686_23_gram1295_leftRows.map Grid.ofRows
private theorem box27686_23_gram1295_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1295_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1295_left := by decide +kernel

private def box27686_23_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1295_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1295_right : Option (Grid 12) := box27686_23_gram1295_rightRows.map Grid.ofRows
private theorem box27686_23_gram1295_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1295_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1295_right := by decide +kernel

private def box27686_23_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1295_left.bind (run row27686Orientation.signs 6 0x817387a17653637253713270))).map Grid.toRows)
private def box27686_23_gram1296_run0 : Option (Grid 12) := box27686_23_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1296_run0_eq : (box27686_23_gram1295_left.bind (run row27686Orientation.signs 6 0x817387a17653637253713270)) = box27686_23_gram1296_run0 := by decide +kernel

private theorem box27686_23_gram1296_run : box27686_23_gram1295_left.bind (run row27686Orientation.signs 6 0x817387a17653637253713270) = box27686_23_gram1296_run0 :=
  box27686_23_gram1296_run0_eq

private def box27686_23_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1296_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1296_left : Option (Grid 12) := box27686_23_gram1296_leftRows.map Grid.ofRows
private theorem box27686_23_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1296_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1296_left := by decide +kernel

private def box27686_23_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1296_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1296_right : Option (Grid 12) := box27686_23_gram1296_rightRows.map Grid.ofRows
private theorem box27686_23_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1296_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1296_right := by decide +kernel

private def box27686_23_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1296_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b861758193867361732173807398439143763287a184a15471637153714371405184a0849063703270983043a76175a073807350737653607275a1a4715471a3717031))).map Grid.toRows)
private def box27686_23_gram1297_run0 : Option (Grid 12) := box27686_23_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1297_run0_eq : (box27686_23_gram1296_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b861758193867361732173807398439143763287a184a15471637153714371405184a0849063703270983043a76175a073807350737653607275a1a4715471a3717031)) = box27686_23_gram1297_run0 := by decide +kernel

private def box27686_23_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1297_run0.bind (run row27686Orientation.signs 12 0x98b6967597839753984387a186719541762184a096b86175))).map Grid.toRows)
private def box27686_23_gram1297_run32 : Option (Grid 12) := box27686_23_gram1297_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1297_run32_eq : (box27686_23_gram1297_run0.bind (run row27686Orientation.signs 12 0x98b6967597839753984387a186719541762184a096b86175)) = box27686_23_gram1297_run32 := by decide +kernel

private theorem box27686_23_gram1297_run : box27686_23_gram1296_left.bind (run row27686Orientation.signs 44 0x98b6967597839753984387a186719541762184a096b861758193867361732173807398439143763287a184a15471637153714371405184a0849063703270983043a76175a073807350737653607275a1a4715471a3717031) = box27686_23_gram1297_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967597839753984387a186719541762184a096b861758193867361732173807398439143763287a184a15471637153714371405184a0849063703270983043a76175a073807350737653607275a1a4715471a3717031 box27686_23_gram1297_run0_eq (box27686_23_gram1297_run32_eq)

def box27686_23_gram1297 : Tree 12 := .close 44 0x98b6967597839753984387a186719541762184a096b861758193867361732173807398439143763287a184a15471637153714371405184a0849063703270983043a76175a073807350737653607275a1a4715471a3717031
private theorem box27686_23_gram1297_checked : box27686_23_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1296_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1297_run (by decide +kernel)

private def box27686_23_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1296_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1298_run0 : Option (Grid 12) := box27686_23_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1298_run0_eq : (box27686_23_gram1296_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a371537143717031)) = box27686_23_gram1298_run0 := by decide +kernel

private def box27686_23_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1298_run0.bind (run row27686Orientation.signs 8 0x86b996b898b69675978387a186719541))).map Grid.toRows)
private def box27686_23_gram1298_run32 : Option (Grid 12) := box27686_23_gram1298_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1298_run32_eq : (box27686_23_gram1298_run0.bind (run row27686Orientation.signs 8 0x86b996b898b69675978387a186719541)) = box27686_23_gram1298_run32 := by decide +kernel

private theorem box27686_23_gram1298_run : box27686_23_gram1296_right.bind (run row27686Orientation.signs 40 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a371537143717031) = box27686_23_gram1298_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a371537143717031 box27686_23_gram1298_run0_eq (box27686_23_gram1298_run32_eq)

def box27686_23_gram1298 : Tree 12 := .close 40 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983043a761755273817380737653607287a175a1a471a371537143717031
private theorem box27686_23_gram1298_checked : box27686_23_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1296_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1298_run (by decide +kernel)

def box27686_23_gram1296 : Tree 12 := .split 6 0x817387a17653637253713270 1 7 (-31734926331189) box27686_23_gram1297 box27686_23_gram1298
private theorem box27686_23_gram1296_checked : box27686_23_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1295_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1296_run box27686_23_gram1296_left_eq box27686_23_gram1296_right_eq box27686_23_gram1297_checked box27686_23_gram1298_checked

private def box27686_23_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1295_right.bind (run row27686Orientation.signs 6 0x765363726072537170313270))).map Grid.toRows)
private def box27686_23_gram1299_run0 : Option (Grid 12) := box27686_23_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1299_run0_eq : (box27686_23_gram1295_right.bind (run row27686Orientation.signs 6 0x765363726072537170313270)) = box27686_23_gram1299_run0 := by decide +kernel

private theorem box27686_23_gram1299_run : box27686_23_gram1295_right.bind (run row27686Orientation.signs 6 0x765363726072537170313270) = box27686_23_gram1299_run0 :=
  box27686_23_gram1299_run0_eq

private def box27686_23_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1299_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1299_left : Option (Grid 12) := box27686_23_gram1299_leftRows.map Grid.ofRows
private theorem box27686_23_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1299_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1299_left := by decide +kernel

private def box27686_23_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1299_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1299_right : Option (Grid 12) := box27686_23_gram1299_rightRows.map Grid.ofRows
private theorem box27686_23_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1299_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1299_right := by decide +kernel

private def box27686_23_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1299_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b86175819386736173217391436352763287a1547163714371405163703270983043a7617552738173a073807350737653607287a175a1a4715471a371537170316370))).map Grid.toRows)
private def box27686_23_gram1300_run0 : Option (Grid 12) := box27686_23_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1300_run0_eq : (box27686_23_gram1299_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b86175819386736173217391436352763287a1547163714371405163703270983043a7617552738173a073807350737653607287a175a1a4715471a371537170316370)) = box27686_23_gram1300_run0 := by decide +kernel

private def box27686_23_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1300_run0.bind (run row27686Orientation.signs 12 0x98b6967597839753984387a186719541762184a096b86175))).map Grid.toRows)
private def box27686_23_gram1300_run32 : Option (Grid 12) := box27686_23_gram1300_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1300_run32_eq : (box27686_23_gram1300_run0.bind (run row27686Orientation.signs 12 0x98b6967597839753984387a186719541762184a096b86175)) = box27686_23_gram1300_run32 := by decide +kernel

private theorem box27686_23_gram1300_run : box27686_23_gram1299_left.bind (run row27686Orientation.signs 44 0x98b6967597839753984387a186719541762184a096b86175819386736173217391436352763287a1547163714371405163703270983043a7617552738173a073807350737653607287a175a1a4715471a371537170316370) = box27686_23_gram1300_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967597839753984387a186719541762184a096b86175819386736173217391436352763287a1547163714371405163703270983043a7617552738173a073807350737653607287a175a1a4715471a371537170316370 box27686_23_gram1300_run0_eq (box27686_23_gram1300_run32_eq)

def box27686_23_gram1300 : Tree 12 := .close 44 0x98b6967597839753984387a186719541762184a096b86175819386736173217391436352763287a1547163714371405163703270983043a7617552738173a073807350737653607287a175a1a4715471a371537170316370
private theorem box27686_23_gram1300_checked : box27686_23_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1299_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1300_run (by decide +kernel)

private def box27686_23_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1299_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983061755273817380737653607287a175a15371437170316370))).map Grid.toRows)
private def box27686_23_gram1301_run0 : Option (Grid 12) := box27686_23_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1301_run0_eq : (box27686_23_gram1299_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983061755273817380737653607287a175a15371437170316370)) = box27686_23_gram1301_run0 := by decide +kernel

private def box27686_23_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1301_run0.bind (run row27686Orientation.signs 6 0x86b996b898b69675978387a1))).map Grid.toRows)
private def box27686_23_gram1301_run32 : Option (Grid 12) := box27686_23_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1301_run32_eq : (box27686_23_gram1301_run0.bind (run row27686Orientation.signs 6 0x86b996b898b69675978387a1)) = box27686_23_gram1301_run32 := by decide +kernel

private theorem box27686_23_gram1301_run : box27686_23_gram1299_right.bind (run row27686Orientation.signs 38 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983061755273817380737653607287a175a15371437170316370) = box27686_23_gram1301_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983061755273817380737653607287a175a15371437170316370 box27686_23_gram1301_run0_eq (box27686_23_gram1301_run32_eq)

def box27686_23_gram1301 : Tree 12 := .close 38 0x86b996b898b69675978387a1867195417621983096b861758673817361732173807391436352763287a15471637163703270983061755273817380737653607287a175a15371437170316370
private theorem box27686_23_gram1301_checked : box27686_23_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1299_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1301_run (by decide +kernel)

def box27686_23_gram1299 : Tree 12 := .split 6 0x765363726072537170313270 1 7 (-31734926331189) box27686_23_gram1300 box27686_23_gram1301
private theorem box27686_23_gram1299_checked : box27686_23_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1295_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1299_run box27686_23_gram1299_left_eq box27686_23_gram1299_right_eq box27686_23_gram1300_checked box27686_23_gram1301_checked

def box27686_23_gram1295 : Tree 12 := .split 5 0x765363727653637275a1 3 7 (95777438773705) box27686_23_gram1296 box27686_23_gram1299
private theorem box27686_23_gram1295_checked : box27686_23_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1294_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1295_run box27686_23_gram1295_left_eq box27686_23_gram1295_right_eq box27686_23_gram1296_checked box27686_23_gram1299_checked

private def box27686_23_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1294_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_23_gram1302_run0 : Option (Grid 12) := box27686_23_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1302_run0_eq : (box27686_23_gram1294_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_23_gram1302_run0 := by decide +kernel

private theorem box27686_23_gram1302_run : box27686_23_gram1294_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_23_gram1302_run0 :=
  box27686_23_gram1302_run0_eq

private def box27686_23_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1302_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1302_left : Option (Grid 12) := box27686_23_gram1302_leftRows.map Grid.ofRows
private theorem box27686_23_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1302_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1302_left := by decide +kernel

private def box27686_23_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1302_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1302_right : Option (Grid 12) := box27686_23_gram1302_rightRows.map Grid.ofRows
private theorem box27686_23_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1302_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1302_right := by decide +kernel

private def box27686_23_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1302_left.bind (run row27686Orientation.signs 9 0x637252737653637232707653637253717031))).map Grid.toRows)
private def box27686_23_gram1303_run0 : Option (Grid 12) := box27686_23_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1303_run0_eq : (box27686_23_gram1302_left.bind (run row27686Orientation.signs 9 0x637252737653637232707653637253717031)) = box27686_23_gram1303_run0 := by decide +kernel

private theorem box27686_23_gram1303_run : box27686_23_gram1302_left.bind (run row27686Orientation.signs 9 0x637252737653637232707653637253717031) = box27686_23_gram1303_run0 :=
  box27686_23_gram1303_run0_eq

private def box27686_23_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1303_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1303_left : Option (Grid 12) := box27686_23_gram1303_leftRows.map Grid.ofRows
private theorem box27686_23_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1303_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1303_left := by decide +kernel

private def box27686_23_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1303_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1303_right : Option (Grid 12) := box27686_23_gram1303_rightRows.map Grid.ofRows
private theorem box27686_23_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1303_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1303_right := by decide +kernel

private def box27686_23_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1303_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b86175819386739143635287a15471437140317621983043a761a5527381732173a0738073a6537653635287a175a1a471a371637153717031))).map Grid.toRows)
private def box27686_23_gram1304_run0 : Option (Grid 12) := box27686_23_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1304_run0_eq : (box27686_23_gram1303_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984387a186719541762184a096b86175819386739143635287a15471437140317621983043a761a5527381732173a0738073a6537653635287a175a1a471a371637153717031)) = box27686_23_gram1304_run0 := by decide +kernel

private def box27686_23_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1304_run0.bind (run row27686Orientation.signs 7 0x98b6967597839753984387a18671))).map Grid.toRows)
private def box27686_23_gram1304_run32 : Option (Grid 12) := box27686_23_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1304_run32_eq : (box27686_23_gram1304_run0.bind (run row27686Orientation.signs 7 0x98b6967597839753984387a18671)) = box27686_23_gram1304_run32 := by decide +kernel

private theorem box27686_23_gram1304_run : box27686_23_gram1303_left.bind (run row27686Orientation.signs 39 0x98b6967597839753984387a186719541762184a096b86175819386739143635287a15471437140317621983043a761a5527381732173a0738073a6537653635287a175a1a471a371637153717031) = box27686_23_gram1304_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6967597839753984387a186719541762184a096b86175819386739143635287a15471437140317621983043a761a5527381732173a0738073a6537653635287a175a1a471a371637153717031 box27686_23_gram1304_run0_eq (box27686_23_gram1304_run32_eq)

def box27686_23_gram1304 : Tree 12 := .close 39 0x98b6967597839753984387a186719541762184a096b86175819386739143635287a15471437140317621983043a761a5527381732173a0738073a6537653635287a175a1a471a371637153717031
private theorem box27686_23_gram1304_checked : box27686_23_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1303_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1304_run (by decide +kernel)

private def box27686_23_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1303_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1867195417621983096b886756175867385738173217380736371537176213270983061a5617587a321738073a65376539143635287a175a1a371537143717031))).map Grid.toRows)
private def box27686_23_gram1305_run0 : Option (Grid 12) := box27686_23_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1305_run0_eq : (box27686_23_gram1303_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a1867195417621983096b886756175867385738173217380736371537176213270983061a5617587a321738073a65376539143635287a175a1a371537143717031)) = box27686_23_gram1305_run0 := by decide +kernel

private def box27686_23_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1305_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b696756375978387a1))).map Grid.toRows)
private def box27686_23_gram1305_run32 : Option (Grid 12) := box27686_23_gram1305_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1305_run32_eq : (box27686_23_gram1305_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b696756375978387a1)) = box27686_23_gram1305_run32 := by decide +kernel

private theorem box27686_23_gram1305_run : box27686_23_gram1303_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b696756375978387a1867195417621983096b886756175867385738173217380736371537176213270983061a5617587a321738073a65376539143635287a175a1a371537143717031) = box27686_23_gram1305_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b696756375978387a1867195417621983096b886756175867385738173217380736371537176213270983061a5617587a321738073a65376539143635287a175a1a371537143717031 box27686_23_gram1305_run0_eq (box27686_23_gram1305_run32_eq)

def box27686_23_gram1305 : Tree 12 := .close 40 0x63b996b8b39898b696756375978387a1867195417621983096b886756175867385738173217380736371537176213270983061a5617587a321738073a65376539143635287a175a1a371537143717031
private theorem box27686_23_gram1305_checked : box27686_23_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1303_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1305_run (by decide +kernel)

def box27686_23_gram1303 : Tree 12 := .split 9 0x637252737653637232707653637253717031 1 7 (-31734926331189) box27686_23_gram1304 box27686_23_gram1305
private theorem box27686_23_gram1303_checked : box27686_23_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1302_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1303_run box27686_23_gram1303_left_eq box27686_23_gram1303_right_eq box27686_23_gram1304_checked box27686_23_gram1305_checked

private def box27686_23_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1302_right.bind (run row27686Orientation.signs 12 0x8490983080737653637287a1405150313270507353717031))).map Grid.toRows)
private def box27686_23_gram1306_run0 : Option (Grid 12) := box27686_23_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1306_run0_eq : (box27686_23_gram1302_right.bind (run row27686Orientation.signs 12 0x8490983080737653637287a1405150313270507353717031)) = box27686_23_gram1306_run0 := by decide +kernel

private theorem box27686_23_gram1306_run : box27686_23_gram1302_right.bind (run row27686Orientation.signs 12 0x8490983080737653637287a1405150313270507353717031) = box27686_23_gram1306_run0 :=
  box27686_23_gram1306_run0_eq

private def box27686_23_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1306_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1306_left : Option (Grid 12) := box27686_23_gram1306_leftRows.map Grid.ofRows
private theorem box27686_23_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1306_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1306_left := by decide +kernel

private def box27686_23_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1306_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1306_right : Option (Grid 12) := box27686_23_gram1306_rightRows.map Grid.ofRows
private theorem box27686_23_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1306_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1306_right := by decide +kernel

private def box27686_23_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1306_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a653984391436352547153714371405184a063703270864084a743a787a352738173a07380737653645364726372a072607287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1307_run0 : Option (Grid 12) := box27686_23_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1307_run0_eq : (box27686_23_gram1306_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a653984391436352547153714371405184a063703270864084a743a787a352738173a07380737653645364726372a072607287a175a1a4715471a3716371537143717031)) = box27686_23_gram1307_run0 := by decide +kernel

private def box27686_23_gram1307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1307_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a6539843))).map Grid.toRows)
private def box27686_23_gram1307_run32 : Option (Grid 12) := box27686_23_gram1307_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1307_run32_eq : (box27686_23_gram1307_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a6539843)) = box27686_23_gram1307_run32 := by decide +kernel

private theorem box27686_23_gram1307_run : box27686_23_gram1306_left.bind (run row27686Orientation.signs 53 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a653984391436352547153714371405184a063703270864084a743a787a352738173a07380737653645364726372a072607287a175a1a4715471a3716371537143717031) = box27686_23_gram1307_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a653984391436352547153714371405184a063703270864084a743a787a352738173a07380737653645364726372a072607287a175a1a4715471a3716371537143717031 box27686_23_gram1307_run0_eq (box27686_23_gram1307_run32_eq)

def box27686_23_gram1307 : Tree 12 := .close 53 0x86b996b898b696758675978385739753984387a195418541762184a096b861a5819321738073a653984391436352547153714371405184a063703270864084a743a787a352738173a07380737653645364726372a072607287a175a1a4715471a3716371537143717031
private theorem box27686_23_gram1307_checked : box27686_23_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1306_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1307_run (by decide +kernel)

private def box27686_23_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1306_right.bind (run row27686Orientation.signs 32 0x85628671826186b996b896758675617597838573827387a1867195417621983061a5817321738073a6539143635287a1547153713270632052738173607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_23_gram1308_run0 : Option (Grid 12) := box27686_23_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1308_run0_eq : (box27686_23_gram1306_right.bind (run row27686Orientation.signs 32 0x85628671826186b996b896758675617597838573827387a1867195417621983061a5817321738073a6539143635287a1547153713270632052738173607287a175a1a371537143717031)) = box27686_23_gram1308_run0 := by decide +kernel

private def box27686_23_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1308_run0.bind (run row27686Orientation.signs 5 0x85628671826186b996b8))).map Grid.toRows)
private def box27686_23_gram1308_run32 : Option (Grid 12) := box27686_23_gram1308_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1308_run32_eq : (box27686_23_gram1308_run0.bind (run row27686Orientation.signs 5 0x85628671826186b996b8)) = box27686_23_gram1308_run32 := by decide +kernel

private theorem box27686_23_gram1308_run : box27686_23_gram1306_right.bind (run row27686Orientation.signs 37 0x85628671826186b996b896758675617597838573827387a1867195417621983061a5817321738073a6539143635287a1547153713270632052738173607287a175a1a371537143717031) = box27686_23_gram1308_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x85628671826186b996b896758675617597838573827387a1867195417621983061a5817321738073a6539143635287a1547153713270632052738173607287a175a1a371537143717031 box27686_23_gram1308_run0_eq (box27686_23_gram1308_run32_eq)

def box27686_23_gram1308 : Tree 12 := .close 37 0x85628671826186b996b896758675617597838573827387a1867195417621983061a5817321738073a6539143635287a1547153713270632052738173607287a175a1a371537143717031
private theorem box27686_23_gram1308_checked : box27686_23_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1306_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1308_run (by decide +kernel)

def box27686_23_gram1306 : Tree 12 := .split 12 0x8490983080737653637287a1405150313270507353717031 1 7 (-31734926331189) box27686_23_gram1307 box27686_23_gram1308
private theorem box27686_23_gram1306_checked : box27686_23_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1302_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1306_run box27686_23_gram1306_left_eq box27686_23_gram1306_right_eq box27686_23_gram1307_checked box27686_23_gram1308_checked

def box27686_23_gram1302 : Tree 12 := .split 2 0x547175a1 3 7 (95777438773705) box27686_23_gram1303 box27686_23_gram1306
private theorem box27686_23_gram1302_checked : box27686_23_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1294_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1302_run box27686_23_gram1302_left_eq box27686_23_gram1302_right_eq box27686_23_gram1303_checked box27686_23_gram1306_checked

def box27686_23_gram1294 : Tree 12 := .split 2 0x32707031 1 10 (82972851789725) box27686_23_gram1295 box27686_23_gram1302
private theorem box27686_23_gram1294_checked : box27686_23_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1294_run box27686_23_gram1294_left_eq box27686_23_gram1294_right_eq box27686_23_gram1295_checked box27686_23_gram1302_checked

def box27686_23_gram1288 : Tree 12 := .split 3 0x923032707031 1 7 (-37428029159915) box27686_23_gram1289 box27686_23_gram1294
theorem box27686_23_gram1288_checked : box27686_23_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1287_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1288_run box27686_23_gram1288_left_eq box27686_23_gram1288_right_eq box27686_23_gram1289_checked box27686_23_gram1294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
