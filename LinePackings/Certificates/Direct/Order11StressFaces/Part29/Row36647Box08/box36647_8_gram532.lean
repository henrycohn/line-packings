module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram531_left.bind (run row36647Orientation.signs 8 0xa26565a2a0626052504140a1a26565a2a06261a5a2656052))).map Grid.toRows)
private def box36647_8_gram532_run0 : Option (Grid 11) := box36647_8_gram532_run0Rows.map Grid.ofRows
private theorem box36647_8_gram532_run0_eq : (box36647_8_gram531_left.bind (run row36647Orientation.signs 8 0xa26565a2a0626052504140a1a26565a2a06261a5a2656052)) = box36647_8_gram532_run0 := by decide +kernel

private def box36647_8_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram532_run0.bind (run row36647Orientation.signs 4 0xa26565a2a0626052))).map Grid.toRows)
private def box36647_8_gram532_run8 : Option (Grid 11) := box36647_8_gram532_run8Rows.map Grid.ofRows
private theorem box36647_8_gram532_run8_eq : (box36647_8_gram532_run0.bind (run row36647Orientation.signs 4 0xa26565a2a0626052)) = box36647_8_gram532_run8 := by decide +kernel

private theorem box36647_8_gram532_run : box36647_8_gram531_left.bind (run row36647Orientation.signs 12 0xa26565a2a0626052504140a1a26565a2a06261a5a2656052) = box36647_8_gram532_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa26565a2a0626052504140a1a26565a2a06261a5a2656052 box36647_8_gram532_run0_eq (box36647_8_gram532_run8_eq)

private def box36647_8_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram532_run8 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram532_left : Option (Grid 11) := box36647_8_gram532_leftRows.map Grid.ofRows
private theorem box36647_8_gram532_left_eq : splitChild? row36647Orientation.signs box36647_8_gram532_run8 0 0 4 5 (172840822932959) false = box36647_8_gram532_left := by decide +kernel

private def box36647_8_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram532_run8 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram532_right : Option (Grid 11) := box36647_8_gram532_rightRows.map Grid.ofRows
private theorem box36647_8_gram532_right_eq : splitChild? row36647Orientation.signs box36647_8_gram532_run8 0 0 4 5 (172840822932959) true = box36647_8_gram532_right := by decide +kernel

private def box36647_8_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram532_left.bind (run row36647Orientation.signs 6 0x904161949154715465a27451))).map Grid.toRows)
private def box36647_8_gram533_run0 : Option (Grid 11) := box36647_8_gram533_run0Rows.map Grid.ofRows
private theorem box36647_8_gram533_run0_eq : (box36647_8_gram532_left.bind (run row36647Orientation.signs 6 0x904161949154715465a27451)) = box36647_8_gram533_run0 := by decide +kernel

private theorem box36647_8_gram533_run : box36647_8_gram532_left.bind (run row36647Orientation.signs 6 0x904161949154715465a27451) = box36647_8_gram533_run0 :=
  box36647_8_gram533_run0_eq

private def box36647_8_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram533_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram533_left : Option (Grid 11) := box36647_8_gram533_leftRows.map Grid.ofRows
private theorem box36647_8_gram533_left_eq : splitChild? row36647Orientation.signs box36647_8_gram533_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram533_left := by decide +kernel

private def box36647_8_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram533_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram533_right : Option (Grid 11) := box36647_8_gram533_rightRows.map Grid.ofRows
private theorem box36647_8_gram533_right_eq : splitChild? row36647Orientation.signs box36647_8_gram533_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram533_right := by decide +kernel

private def box36647_8_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram533_left.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a992a6a496a46591a47694a96498648654))).map Grid.toRows)
private def box36647_8_gram534_run0 : Option (Grid 11) := box36647_8_gram534_run0Rows.map Grid.ofRows
private theorem box36647_8_gram534_run0_eq : (box36647_8_gram533_left.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a992a6a496a46591a47694a96498648654)) = box36647_8_gram534_run0 := by decide +kernel

private def box36647_8_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram534_run0.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a9))).map Grid.toRows)
private def box36647_8_gram534_run8 : Option (Grid 11) := box36647_8_gram534_run8Rows.map Grid.ofRows
private theorem box36647_8_gram534_run8_eq : (box36647_8_gram534_run0.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a9)) = box36647_8_gram534_run8 := by decide +kernel

private def box36647_8_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram534_run8.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a961))).map Grid.toRows)
private def box36647_8_gram534_run16 : Option (Grid 11) := box36647_8_gram534_run16Rows.map Grid.ofRows
private theorem box36647_8_gram534_run16_eq : (box36647_8_gram534_run8.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a961)) = box36647_8_gram534_run16 := by decide +kernel

private def box36647_8_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram534_run16.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320))).map Grid.toRows)
private def box36647_8_gram534_run24 : Option (Grid 11) := box36647_8_gram534_run24Rows.map Grid.ofRows
private theorem box36647_8_gram534_run24_eq : (box36647_8_gram534_run16.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320)) = box36647_8_gram534_run24 := by decide +kernel

private def box36647_8_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram534_run24.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a953973197))).map Grid.toRows)
private def box36647_8_gram534_run32 : Option (Grid 11) := box36647_8_gram534_run32Rows.map Grid.ofRows
private theorem box36647_8_gram534_run32_eq : (box36647_8_gram534_run24.bind (run row36647Orientation.signs 8 0x3210327631766385637276918541321081a953973197)) = box36647_8_gram534_run32 := by decide +kernel

private def box36647_8_gram534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram534_run32.bind (run row36647Orientation.signs 3 0x321032763176))).map Grid.toRows)
private def box36647_8_gram534_run40 : Option (Grid 11) := box36647_8_gram534_run40Rows.map Grid.ofRows
private theorem box36647_8_gram534_run40_eq : (box36647_8_gram534_run32.bind (run row36647Orientation.signs 3 0x321032763176)) = box36647_8_gram534_run40 := by decide +kernel

private theorem box36647_8_gram534_run : box36647_8_gram533_left.bind (run row36647Orientation.signs 43 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a992a6a496a46591a47694a96498648654) = box36647_8_gram534_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a992a6a496a46591a47694a96498648654 box36647_8_gram534_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a9 box36647_8_gram534_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a961 box36647_8_gram534_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320 box36647_8_gram534_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x3210327631766385637276918541321081a953973197 box36647_8_gram534_run32_eq (box36647_8_gram534_run40_eq)))))

def box36647_8_gram534 : Tree 11 := .close 43 0x3210327631766385637276918541321081a95397319795a672a5a7657165a7917691a9619320312092a671652165618490a17691a96181a921a986a491a461a46184a96481a992a6a496a46591a47694a96498648654
private theorem box36647_8_gram534_checked : box36647_8_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram533_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram534_run (by decide +kernel)

private def box36647_8_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram533_right.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a642a6a46591a476946194a96498649164))).map Grid.toRows)
private def box36647_8_gram535_run0 : Option (Grid 11) := box36647_8_gram535_run0Rows.map Grid.ofRows
private theorem box36647_8_gram535_run0_eq : (box36647_8_gram533_right.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a642a6a46591a476946194a96498649164)) = box36647_8_gram535_run0 := by decide +kernel

private def box36647_8_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram535_run0.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a6))).map Grid.toRows)
private def box36647_8_gram535_run8 : Option (Grid 11) := box36647_8_gram535_run8Rows.map Grid.ofRows
private theorem box36647_8_gram535_run8_eq : (box36647_8_gram535_run0.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a6)) = box36647_8_gram535_run8 := by decide +kernel

private def box36647_8_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram535_run8.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4))).map Grid.toRows)
private def box36647_8_gram535_run16 : Option (Grid 11) := box36647_8_gram535_run16Rows.map Grid.ofRows
private theorem box36647_8_gram535_run16_eq : (box36647_8_gram535_run8.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4)) = box36647_8_gram535_run16 := by decide +kernel

private def box36647_8_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram535_run16.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a461))).map Grid.toRows)
private def box36647_8_gram535_run24 : Option (Grid 11) := box36647_8_gram535_run24Rows.map Grid.ofRows
private theorem box36647_8_gram535_run24_eq : (box36647_8_gram535_run16.bind (run row36647Orientation.signs 8 0x93a19371a9613120321031977165216591a46154937293a17691a961a461)) = box36647_8_gram535_run24 := by decide +kernel

private def box36647_8_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram535_run24.bind (run row36647Orientation.signs 7 0x93a19371a9613120321031977165))).map Grid.toRows)
private def box36647_8_gram535_run32 : Option (Grid 11) := box36647_8_gram535_run32Rows.map Grid.ofRows
private theorem box36647_8_gram535_run32_eq : (box36647_8_gram535_run24.bind (run row36647Orientation.signs 7 0x93a19371a9613120321031977165)) = box36647_8_gram535_run32 := by decide +kernel

private theorem box36647_8_gram535_run : box36647_8_gram533_right.bind (run row36647Orientation.signs 39 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a642a6a46591a476946194a96498649164) = box36647_8_gram535_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a642a6a46591a476946194a96498649164 box36647_8_gram535_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a6 box36647_8_gram535_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4 box36647_8_gram535_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x93a19371a9613120321031977165216591a46154937293a17691a961a461 box36647_8_gram535_run24_eq (box36647_8_gram535_run32_eq))))

def box36647_8_gram535 : Tree 11 := .close 39 0x93a19371a9613120321031977165216591a46154937293a17691a961a46164513270312092a6a1657165216591a4618470427691a961425181a921a992a642a6a46591a476946194a96498649164
private theorem box36647_8_gram535_checked : box36647_8_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram533_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram535_run (by decide +kernel)

def box36647_8_gram533 : Tree 11 := .split 6 0x904161949154715465a27451 4 6 (-172840822932960) box36647_8_gram534 box36647_8_gram535
private theorem box36647_8_gram533_checked : box36647_8_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram532_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram533_run box36647_8_gram533_left_eq box36647_8_gram533_right_eq box36647_8_gram534_checked box36647_8_gram535_checked

private def box36647_8_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram532_right.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964865465a2a062605250a140a1a4515041))).map Grid.toRows)
private def box36647_8_gram536_run0 : Option (Grid 11) := box36647_8_gram536_run0Rows.map Grid.ofRows
private theorem box36647_8_gram536_run0_eq : (box36647_8_gram532_right.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964865465a2a062605250a140a1a4515041)) = box36647_8_gram536_run0 := by decide +kernel

private def box36647_8_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run0.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964))).map Grid.toRows)
private def box36647_8_gram536_run8 : Option (Grid 11) := box36647_8_gram536_run8Rows.map Grid.ofRows
private theorem box36647_8_gram536_run8_eq : (box36647_8_gram536_run0.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964)) = box36647_8_gram536_run8 := by decide +kernel

private def box36647_8_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run8.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a0626052))).map Grid.toRows)
private def box36647_8_gram536_run16 : Option (Grid 11) := box36647_8_gram536_run16Rows.map Grid.ofRows
private theorem box36647_8_gram536_run16_eq : (box36647_8_gram536_run8.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a0626052)) = box36647_8_gram536_run16 := by decide +kernel

private def box36647_8_gram536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run16.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961))).map Grid.toRows)
private def box36647_8_gram536_run24 : Option (Grid 11) := box36647_8_gram536_run24Rows.map Grid.ofRows
private theorem box36647_8_gram536_run24_eq : (box36647_8_gram536_run16.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961)) = box36647_8_gram536_run24 := by decide +kernel

private def box36647_8_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run24.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a9))).map Grid.toRows)
private def box36647_8_gram536_run32 : Option (Grid 11) := box36647_8_gram536_run32Rows.map Grid.ofRows
private theorem box36647_8_gram536_run32_eq : (box36647_8_gram536_run24.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a9)) = box36647_8_gram536_run32 := by decide +kernel

private def box36647_8_gram536_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run32.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184))).map Grid.toRows)
private def box36647_8_gram536_run40 : Option (Grid 11) := box36647_8_gram536_run40Rows.map Grid.ofRows
private theorem box36647_8_gram536_run40_eq : (box36647_8_gram536_run32.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184)) = box36647_8_gram536_run40 := by decide +kernel

private def box36647_8_gram536_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run40.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a9619320))).map Grid.toRows)
private def box36647_8_gram536_run48 : Option (Grid 11) := box36647_8_gram536_run48Rows.map Grid.ofRows
private theorem box36647_8_gram536_run48_eq : (box36647_8_gram536_run40.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a9619320)) = box36647_8_gram536_run48 := by decide +kernel

private def box36647_8_gram536_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run48.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a67165))).map Grid.toRows)
private def box36647_8_gram536_run56 : Option (Grid 11) := box36647_8_gram536_run56Rows.map Grid.ofRows
private theorem box36647_8_gram536_run56_eq : (box36647_8_gram536_run48.bind (run row36647Orientation.signs 8 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a67165)) = box36647_8_gram536_run56 := by decide +kernel

private def box36647_8_gram536_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run56.bind (run row36647Orientation.signs 8 0x3176638571656193937263727691854131203210))).map Grid.toRows)
private def box36647_8_gram536_run64 : Option (Grid 11) := box36647_8_gram536_run64Rows.map Grid.ofRows
private theorem box36647_8_gram536_run64_eq : (box36647_8_gram536_run56.bind (run row36647Orientation.signs 8 0x3176638571656193937263727691854131203210)) = box36647_8_gram536_run64 := by decide +kernel

private def box36647_8_gram536_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram536_run64.bind (run row36647Orientation.signs 2 0x31766385))).map Grid.toRows)
private def box36647_8_gram536_run72 : Option (Grid 11) := box36647_8_gram536_run72Rows.map Grid.ofRows
private theorem box36647_8_gram536_run72_eq : (box36647_8_gram536_run64.bind (run row36647Orientation.signs 2 0x31766385)) = box36647_8_gram536_run72 := by decide +kernel

private theorem box36647_8_gram536_run : box36647_8_gram532_right.bind (run row36647Orientation.signs 74 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964865465a2a062605250a140a1a4515041) = box36647_8_gram536_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964865465a2a062605250a140a1a4515041 box36647_8_gram536_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964 box36647_8_gram536_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a0626052 box36647_8_gram536_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961 box36647_8_gram536_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a9 box36647_8_gram536_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184 box36647_8_gram536_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a9619320 box36647_8_gram536_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a67165 box36647_8_gram536_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x3176638571656193937263727691854131203210 box36647_8_gram536_run64_eq (box36647_8_gram536_run72_eq)))))))))

def box36647_8_gram536 : Tree 11 := .close 74 0x317663857165619393726372769185413120321081a931a921a963a8539795a692a6716591a46184986493727691a391a96193203120321064a992a67165216591a46184937290a17691a96131403120321064a981a921a992a691a46184715440a1a961745131408165769461847154a062605240a1745190415041854081a991a4a964865465a2a062605250a140a1a4515041
private theorem box36647_8_gram536_checked : box36647_8_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram532_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram536_run (by decide +kernel)

def box36647_8_gram532 : Tree 11 := .split 12 0xa26565a2a0626052504140a1a26565a2a06261a5a2656052 4 5 (172840822932959) box36647_8_gram533 box36647_8_gram536
theorem box36647_8_gram532_checked : box36647_8_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram531_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram532_run box36647_8_gram532_left_eq box36647_8_gram532_right_eq box36647_8_gram533_checked box36647_8_gram536_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
