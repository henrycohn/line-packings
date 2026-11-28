module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram536_right.bind (run row27686Orientation.signs 4 0x43a771a3a471a351))).map Grid.toRows)
private def box27686_25_gram792_run0 : Option (Grid 12) := box27686_25_gram792_run0Rows.map Grid.ofRows
private theorem box27686_25_gram792_run0_eq : (box27686_25_gram536_right.bind (run row27686Orientation.signs 4 0x43a771a3a471a351)) = box27686_25_gram792_run0 := by decide +kernel

private theorem box27686_25_gram792_run : box27686_25_gram536_right.bind (run row27686Orientation.signs 4 0x43a771a3a471a351) = box27686_25_gram792_run0 :=
  box27686_25_gram792_run0_eq

private def box27686_25_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram792_run0 0 0 3 7 (-2370698783749) false).map Grid.toRows)
private def box27686_25_gram792_left : Option (Grid 12) := box27686_25_gram792_leftRows.map Grid.ofRows
private theorem box27686_25_gram792_left_eq : splitChild? row27686Orientation.signs box27686_25_gram792_run0 0 0 3 7 (-2370698783749) false = box27686_25_gram792_left := by decide +kernel

private def box27686_25_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram792_run0 0 0 3 7 (-2370698783749) true).map Grid.toRows)
private def box27686_25_gram792_right : Option (Grid 12) := box27686_25_gram792_rightRows.map Grid.ofRows
private theorem box27686_25_gram792_right_eq : splitChild? row27686Orientation.signs box27686_25_gram792_run0 0 0 3 7 (-2370698783749) true = box27686_25_gram792_right := by decide +kernel

private def box27686_25_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram792_left.bind (run row27686Orientation.signs 32 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b39890839873a273827373a180a15371a341a0317031403132709740981087a381a380a3a173a073914375a173a1a471a37143719741a0317031403171a3a17391434371))).map Grid.toRows)
private def box27686_25_gram793_run0 : Option (Grid 12) := box27686_25_gram793_run0Rows.map Grid.ofRows
private theorem box27686_25_gram793_run0_eq : (box27686_25_gram792_left.bind (run row27686Orientation.signs 32 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b39890839873a273827373a180a15371a341a0317031403132709740981087a381a380a3a173a073914375a173a1a471a37143719741a0317031403171a3a17391434371)) = box27686_25_gram793_run0 := by decide +kernel

private def box27686_25_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram793_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b3989083))).map Grid.toRows)
private def box27686_25_gram793_run32 : Option (Grid 12) := box27686_25_gram793_run32Rows.map Grid.ofRows
private theorem box27686_25_gram793_run32_eq : (box27686_25_gram793_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b3989083)) = box27686_25_gram793_run32 := by decide +kernel

private def box27686_25_gram793_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram793_run32.bind (run row27686Orientation.signs 12 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b198))).map Grid.toRows)
private def box27686_25_gram793_run64 : Option (Grid 12) := box27686_25_gram793_run64Rows.map Grid.ofRows
private theorem box27686_25_gram793_run64_eq : (box27686_25_gram793_run32.bind (run row27686Orientation.signs 12 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b198)) = box27686_25_gram793_run64 := by decide +kernel

private theorem box27686_25_gram793_run : box27686_25_gram792_left.bind (run row27686Orientation.signs 76 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b39890839873a273827373a180a15371a341a0317031403132709740981087a381a380a3a173a073914375a173a1a471a37143719741a0317031403171a3a17391434371) = box27686_25_gram793_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b39890839873a273827373a180a15371a341a0317031403132709740981087a381a380a3a173a073914375a173a1a471a37143719741a0317031403171a3a17391434371 box27686_25_gram793_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b3989083 box27686_25_gram793_run32_eq (box27686_25_gram793_run64_eq))

def box27686_25_gram793 : Tree 12 := .close 76 0x52b6b265b573527375a173a1b7815371b7a8b2a8b398b1989873a273a173917387a175a173a182a1ba81827032709740b19887a375a381a380a3b1939873a273a1739173807387a1a031703132a097409140b3a8b39890839873a273827373a180a15371a341a0317031403132709740981087a381a380a3a173a073914375a173a1a471a37143719741a0317031403171a3a17391434371
private theorem box27686_25_gram793_checked : box27686_25_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram793_run (by decide +kernel)

private def box27686_25_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram792_right.bind (run row27686Orientation.signs 5 0x84a787a387a1a471a173))).map Grid.toRows)
private def box27686_25_gram794_run0 : Option (Grid 12) := box27686_25_gram794_run0Rows.map Grid.ofRows
private theorem box27686_25_gram794_run0_eq : (box27686_25_gram792_right.bind (run row27686Orientation.signs 5 0x84a787a387a1a471a173)) = box27686_25_gram794_run0 := by decide +kernel

private theorem box27686_25_gram794_run : box27686_25_gram792_right.bind (run row27686Orientation.signs 5 0x84a787a387a1a471a173) = box27686_25_gram794_run0 :=
  box27686_25_gram794_run0_eq

private def box27686_25_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram794_run0 0 0 1 10 (177254989214291) false).map Grid.toRows)
private def box27686_25_gram794_left : Option (Grid 12) := box27686_25_gram794_leftRows.map Grid.ofRows
private theorem box27686_25_gram794_left_eq : splitChild? row27686Orientation.signs box27686_25_gram794_run0 0 0 1 10 (177254989214291) false = box27686_25_gram794_left := by decide +kernel

private def box27686_25_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram794_run0 0 0 1 10 (177254989214291) true).map Grid.toRows)
private def box27686_25_gram794_right : Option (Grid 12) := box27686_25_gram794_rightRows.map Grid.ofRows
private theorem box27686_25_gram794_right_eq : splitChild? row27686Orientation.signs box27686_25_gram794_run0 0 0 1 10 (177254989214291) true = box27686_25_gram794_right := by decide +kernel

private def box27686_25_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram794_left.bind (run row27686Orientation.signs 15 0x97a3a940a98398408471a341a03181a380a34371a341a03187a182a1a471))).map Grid.toRows)
private def box27686_25_gram795_run0 : Option (Grid 12) := box27686_25_gram795_run0Rows.map Grid.ofRows
private theorem box27686_25_gram795_run0_eq : (box27686_25_gram794_left.bind (run row27686Orientation.signs 15 0x97a3a940a98398408471a341a03181a380a34371a341a03187a182a1a471)) = box27686_25_gram795_run0 := by decide +kernel

private theorem box27686_25_gram795_run : box27686_25_gram794_left.bind (run row27686Orientation.signs 15 0x97a3a940a98398408471a341a03181a380a34371a341a03187a182a1a471) = box27686_25_gram795_run0 :=
  box27686_25_gram795_run0_eq

private def box27686_25_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram795_run0 0 0 1 7 (-104287193690727) false).map Grid.toRows)
private def box27686_25_gram795_left : Option (Grid 12) := box27686_25_gram795_leftRows.map Grid.ofRows
private theorem box27686_25_gram795_left_eq : splitChild? row27686Orientation.signs box27686_25_gram795_run0 0 0 1 7 (-104287193690727) false = box27686_25_gram795_left := by decide +kernel

private def box27686_25_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram795_run0 0 0 1 7 (-104287193690727) true).map Grid.toRows)
private def box27686_25_gram795_right : Option (Grid 12) := box27686_25_gram795_rightRows.map Grid.ofRows
private theorem box27686_25_gram795_right_eq : splitChild? row27686Orientation.signs box27686_25_gram795_run0 0 0 1 7 (-104287193690727) true = box27686_25_gram795_right := by decide +kernel

private def box27686_25_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram795_left.bind (run row27686Orientation.signs 6 0xa940a341403175a1a4714371))).map Grid.toRows)
private def box27686_25_gram796_run0 : Option (Grid 12) := box27686_25_gram796_run0Rows.map Grid.ofRows
private theorem box27686_25_gram796_run0_eq : (box27686_25_gram795_left.bind (run row27686Orientation.signs 6 0xa940a341403175a1a4714371)) = box27686_25_gram796_run0 := by decide +kernel

private theorem box27686_25_gram796_run : box27686_25_gram795_left.bind (run row27686Orientation.signs 6 0xa940a341403175a1a4714371) = box27686_25_gram796_run0 :=
  box27686_25_gram796_run0_eq

private def box27686_25_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram796_run0 0 0 3 7 (8656855455955) false).map Grid.toRows)
private def box27686_25_gram796_left : Option (Grid 12) := box27686_25_gram796_leftRows.map Grid.ofRows
private theorem box27686_25_gram796_left_eq : splitChild? row27686Orientation.signs box27686_25_gram796_run0 0 0 3 7 (8656855455955) false = box27686_25_gram796_left := by decide +kernel

private def box27686_25_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram796_run0 0 0 3 7 (8656855455955) true).map Grid.toRows)
private def box27686_25_gram796_right : Option (Grid 12) := box27686_25_gram796_rightRows.map Grid.ofRows
private theorem box27686_25_gram796_right_eq : splitChild? row27686Orientation.signs box27686_25_gram796_run0 0 0 3 7 (8656855455955) true = box27686_25_gram796_right := by decide +kernel

private def box27686_25_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram796_left.bind (run row27686Orientation.signs 28 0x32a0a273917332a09740b39890a3a273a031a940b3a890a3a9839873a073a34140313270a9409840974097a387a390a38493a07343717031))).map Grid.toRows)
private def box27686_25_gram797_run0 : Option (Grid 12) := box27686_25_gram797_run0Rows.map Grid.ofRows
private theorem box27686_25_gram797_run0_eq : (box27686_25_gram796_left.bind (run row27686Orientation.signs 28 0x32a0a273917332a09740b39890a3a273a031a940b3a890a3a9839873a073a34140313270a9409840974097a387a390a38493a07343717031)) = box27686_25_gram797_run0 := by decide +kernel

private theorem box27686_25_gram797_run : box27686_25_gram796_left.bind (run row27686Orientation.signs 28 0x32a0a273917332a09740b39890a3a273a031a940b3a890a3a9839873a073a34140313270a9409840974097a387a390a38493a07343717031) = box27686_25_gram797_run0 :=
  box27686_25_gram797_run0_eq

private def box27686_25_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram797_run0 0 0 1 10 (170184691819190) false).map Grid.toRows)
private def box27686_25_gram797_left : Option (Grid 12) := box27686_25_gram797_leftRows.map Grid.ofRows
private theorem box27686_25_gram797_left_eq : splitChild? row27686Orientation.signs box27686_25_gram797_run0 0 0 1 10 (170184691819190) false = box27686_25_gram797_left := by decide +kernel

private def box27686_25_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram797_run0 0 0 1 10 (170184691819190) true).map Grid.toRows)
private def box27686_25_gram797_right : Option (Grid 12) := box27686_25_gram797_rightRows.map Grid.ofRows
private theorem box27686_25_gram797_right_eq : splitChild? row27686Orientation.signs box27686_25_gram797_run0 0 0 1 10 (170184691819190) true = box27686_25_gram797_right := by decide +kernel

private def box27686_25_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram797_left.bind (run row27686Orientation.signs 32 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81b781a03132a0b7a8b398b19887a375a381a3b1939873a273a07387a153a1ba81a341a03132a09140b3a887a381a390a3b193a273a07375a154a1a471a341a031))).map Grid.toRows)
private def box27686_25_gram798_run0 : Option (Grid 12) := box27686_25_gram798_run0Rows.map Grid.ofRows
private theorem box27686_25_gram798_run0_eq : (box27686_25_gram797_left.bind (run row27686Orientation.signs 32 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81b781a03132a0b7a8b398b19887a375a381a3b1939873a273a07387a153a1ba81a341a03132a09140b3a887a381a390a3b193a273a07375a154a1a471a341a031)) = box27686_25_gram798_run0 := by decide +kernel

private def box27686_25_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram798_run0.bind (run row27686Orientation.signs 32 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81))).map Grid.toRows)
private def box27686_25_gram798_run32 : Option (Grid 12) := box27686_25_gram798_run32Rows.map Grid.ofRows
private theorem box27686_25_gram798_run32_eq : (box27686_25_gram798_run0.bind (run row27686Orientation.signs 32 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81)) = box27686_25_gram798_run32 := by decide +kernel

private def box27686_25_gram798_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram798_run32.bind (run row27686Orientation.signs 1 0x7052))).map Grid.toRows)
private def box27686_25_gram798_run64 : Option (Grid 12) := box27686_25_gram798_run64Rows.map Grid.ofRows
private theorem box27686_25_gram798_run64_eq : (box27686_25_gram798_run32.bind (run row27686Orientation.signs 1 0x7052)) = box27686_25_gram798_run64 := by decide +kernel

private theorem box27686_25_gram798_run : box27686_25_gram797_left.bind (run row27686Orientation.signs 65 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81b781a03132a0b7a8b398b19887a375a381a3b1939873a273a07387a153a1ba81a341a03132a09140b3a887a381a390a3b193a273a07375a154a1a471a341a031) = box27686_25_gram798_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81b781a03132a0b7a8b398b19887a375a381a3b1939873a273a07387a153a1ba81a341a03132a09140b3a887a381a390a3b193a273a07375a154a1a471a341a031 box27686_25_gram798_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81 box27686_25_gram798_run32_eq (box27686_25_gram798_run64_eq))

def box27686_25_gram798 : Tree 12 := .close 65 0x7052753253a1a34173415041403132a043b952b6b475b375b793b573a2735273b562b78132a0b7a8b2a8b398b198b375b2659873b573a2738273527387a182a1ba81b781a03132a0b7a8b398b19887a375a381a3b1939873a273a07387a153a1ba81a341a03132a09140b3a887a381a390a3b193a273a07375a154a1a471a341a031
private theorem box27686_25_gram798_checked : box27686_25_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram797_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram798_run (by decide +kernel)

private def box27686_25_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram797_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram799_run0 : Option (Grid 12) := box27686_25_gram799_run0Rows.map Grid.ofRows
private theorem box27686_25_gram799_run0_eq : (box27686_25_gram797_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram799_run0 := by decide +kernel

private theorem box27686_25_gram799_run : box27686_25_gram797_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram799_run0 :=
  box27686_25_gram799_run0_eq

def box27686_25_gram799 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram799_checked : box27686_25_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram799_run (by decide +kernel)

def box27686_25_gram797 : Tree 12 := .split 28 0x32a0a273917332a09740b39890a3a273a031a940b3a890a3a9839873a073a34140313270a9409840974097a387a390a38493a07343717031 1 10 (170184691819190) box27686_25_gram798 box27686_25_gram799
private theorem box27686_25_gram797_checked : box27686_25_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram796_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram797_run box27686_25_gram797_left_eq box27686_25_gram797_right_eq box27686_25_gram798_checked box27686_25_gram799_checked

private def box27686_25_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram796_right.bind (run row27686Orientation.signs 32 0x7052753252b6b573b562b781b198b39752b6b265917497a3b5735273a9b8b7a8b2a8ba81b7815031b198b193a2738273b39875a39873917387a153719740b3a887a375a381a3a3414031327098408493507343717031))).map Grid.toRows)
private def box27686_25_gram800_run0 : Option (Grid 12) := box27686_25_gram800_run0Rows.map Grid.ofRows
private theorem box27686_25_gram800_run0_eq : (box27686_25_gram796_right.bind (run row27686Orientation.signs 32 0x7052753252b6b573b562b781b198b39752b6b265917497a3b5735273a9b8b7a8b2a8ba81b7815031b198b193a2738273b39875a39873917387a153719740b3a887a375a381a3a3414031327098408493507343717031)) = box27686_25_gram800_run0 := by decide +kernel

private def box27686_25_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram800_run0.bind (run row27686Orientation.signs 11 0x7052753252b6b573b562b781b198b39752b6b2659174))).map Grid.toRows)
private def box27686_25_gram800_run32 : Option (Grid 12) := box27686_25_gram800_run32Rows.map Grid.ofRows
private theorem box27686_25_gram800_run32_eq : (box27686_25_gram800_run0.bind (run row27686Orientation.signs 11 0x7052753252b6b573b562b781b198b39752b6b2659174)) = box27686_25_gram800_run32 := by decide +kernel

private theorem box27686_25_gram800_run : box27686_25_gram796_right.bind (run row27686Orientation.signs 43 0x7052753252b6b573b562b781b198b39752b6b265917497a3b5735273a9b8b7a8b2a8ba81b7815031b198b193a2738273b39875a39873917387a153719740b3a887a375a381a3a3414031327098408493507343717031) = box27686_25_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x7052753252b6b573b562b781b198b39752b6b265917497a3b5735273a9b8b7a8b2a8ba81b7815031b198b193a2738273b39875a39873917387a153719740b3a887a375a381a3a3414031327098408493507343717031 box27686_25_gram800_run0_eq (box27686_25_gram800_run32_eq)

def box27686_25_gram800 : Tree 12 := .close 43 0x7052753252b6b573b562b781b198b39752b6b265917497a3b5735273a9b8b7a8b2a8ba81b7815031b198b193a2738273b39875a39873917387a153719740b3a887a375a381a3a3414031327098408493507343717031
private theorem box27686_25_gram800_checked : box27686_25_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram800_run (by decide +kernel)

def box27686_25_gram796 : Tree 12 := .split 6 0xa940a341403175a1a4714371 3 7 (8656855455955) box27686_25_gram797 box27686_25_gram800
private theorem box27686_25_gram796_checked : box27686_25_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram796_run box27686_25_gram796_left_eq box27686_25_gram796_right_eq box27686_25_gram797_checked box27686_25_gram800_checked

private def box27686_25_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram795_right.bind (run row27686Orientation.signs 32 0xa27387a1ba81a4718471a341a031403132a0a940984084a743a787a375a381a371a390a380a3b193a273a0739143a4714371a341a031703140313270a940b3a843a771a3a3417031403173a1a471))).map Grid.toRows)
private def box27686_25_gram801_run0 : Option (Grid 12) := box27686_25_gram801_run0Rows.map Grid.ofRows
private theorem box27686_25_gram801_run0_eq : (box27686_25_gram795_right.bind (run row27686Orientation.signs 32 0xa27387a1ba81a4718471a341a031403132a0a940984084a743a787a375a381a371a390a380a3b193a273a0739143a4714371a341a031703140313270a940b3a843a771a3a3417031403173a1a471)) = box27686_25_gram801_run0 := by decide +kernel

private def box27686_25_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram801_run0.bind (run row27686Orientation.signs 7 0xa27387a1ba81a4718471a341a031))).map Grid.toRows)
private def box27686_25_gram801_run32 : Option (Grid 12) := box27686_25_gram801_run32Rows.map Grid.ofRows
private theorem box27686_25_gram801_run32_eq : (box27686_25_gram801_run0.bind (run row27686Orientation.signs 7 0xa27387a1ba81a4718471a341a031)) = box27686_25_gram801_run32 := by decide +kernel

private theorem box27686_25_gram801_run : box27686_25_gram795_right.bind (run row27686Orientation.signs 39 0xa27387a1ba81a4718471a341a031403132a0a940984084a743a787a375a381a371a390a380a3b193a273a0739143a4714371a341a031703140313270a940b3a843a771a3a3417031403173a1a471) = box27686_25_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa27387a1ba81a4718471a341a031403132a0a940984084a743a787a375a381a371a390a380a3b193a273a0739143a4714371a341a031703140313270a940b3a843a771a3a3417031403173a1a471 box27686_25_gram801_run0_eq (box27686_25_gram801_run32_eq)

private def box27686_25_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram801_run32 0 0 3 7 (9797553156235) false).map Grid.toRows)
private def box27686_25_gram801_left : Option (Grid 12) := box27686_25_gram801_leftRows.map Grid.ofRows
private theorem box27686_25_gram801_left_eq : splitChild? row27686Orientation.signs box27686_25_gram801_run32 0 0 3 7 (9797553156235) false = box27686_25_gram801_left := by decide +kernel

private def box27686_25_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram801_run32 0 0 3 7 (9797553156235) true).map Grid.toRows)
private def box27686_25_gram801_right : Option (Grid 12) := box27686_25_gram801_rightRows.map Grid.ofRows
private theorem box27686_25_gram801_right_eq : splitChild? row27686Orientation.signs box27686_25_gram801_run32 0 0 3 7 (9797553156235) true = box27686_25_gram801_right := by decide +kernel

private def box27686_25_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram801_left.bind (run row27686Orientation.signs 32 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a9739873b573a27382735273a173914387a175a173a182a1a471a3715371437132a0a9409740b7a887a375a371a390a370a3b783a273a1732173a0735371703132a0))).map Grid.toRows)
private def box27686_25_gram802_run0 : Option (Grid 12) := box27686_25_gram802_run0Rows.map Grid.ofRows
private theorem box27686_25_gram802_run0_eq : (box27686_25_gram801_left.bind (run row27686Orientation.signs 32 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a9739873b573a27382735273a173914387a175a173a182a1a471a3715371437132a0a9409740b7a887a375a371a390a370a3b783a273a1732173a0735371703132a0)) = box27686_25_gram802_run0 := by decide +kernel

private def box27686_25_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram802_run0.bind (run row27686Orientation.signs 17 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a973))).map Grid.toRows)
private def box27686_25_gram802_run32 : Option (Grid 12) := box27686_25_gram802_run32Rows.map Grid.ofRows
private theorem box27686_25_gram802_run32_eq : (box27686_25_gram802_run0.bind (run row27686Orientation.signs 17 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a973)) = box27686_25_gram802_run32 := by decide +kernel

private theorem box27686_25_gram802_run : box27686_25_gram801_left.bind (run row27686Orientation.signs 49 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a9739873b573a27382735273a173914387a175a173a182a1a471a3715371437132a0a9409740b7a887a375a371a390a370a3b783a273a1732173a0735371703132a0) = box27686_25_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a9739873b573a27382735273a173914387a175a173a182a1a471a3715371437132a0a9409740b7a887a375a371a390a370a3b783a273a1732173a0735371703132a0 box27686_25_gram802_run0_eq (box27686_25_gram802_run32_eq)

def box27686_25_gram802 : Tree 12 := .close 49 0xb753b56275a153a1b7815371a341b2a8b398b198b26575a381a371a3ba93b193a9739873b573a27382735273a173914387a175a173a182a1a471a3715371437132a0a9409740b7a887a375a371a390a370a3b783a273a1732173a0735371703132a0
private theorem box27686_25_gram802_checked : box27686_25_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram801_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram802_run (by decide +kernel)

private def box27686_25_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram801_right.bind (run row27686Orientation.signs 32 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a94097409140b3a8b39843a787a375a390a370a3a273527321736372a471a341a031403132a0a940984043a775a390a38493a273a173a073807353714371703132a0))).map Grid.toRows)
private def box27686_25_gram803_run0 : Option (Grid 12) := box27686_25_gram803_run0Rows.map Grid.ofRows
private theorem box27686_25_gram803_run0_eq : (box27686_25_gram801_right.bind (run row27686Orientation.signs 32 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a94097409140b3a8b39843a787a375a390a370a3a273527321736372a471a341a031403132a0a940984043a775a390a38493a273a173a073807353714371703132a0)) = box27686_25_gram803_run0 := by decide +kernel

private def box27686_25_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram803_run0.bind (run row27686Orientation.signs 23 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a940))).map Grid.toRows)
private def box27686_25_gram803_run32 : Option (Grid 12) := box27686_25_gram803_run32Rows.map Grid.ofRows
private theorem box27686_25_gram803_run32_eq : (box27686_25_gram803_run0.bind (run row27686Orientation.signs 23 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a940)) = box27686_25_gram803_run32 := by decide +kernel

private theorem box27686_25_gram803_run : box27686_25_gram801_right.bind (run row27686Orientation.signs 55 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a94097409140b3a8b39843a787a375a390a370a3a273527321736372a471a341a031403132a0a940984043a775a390a38493a273a173a073807353714371703132a0) = box27686_25_gram803_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a94097409140b3a8b39843a787a375a390a370a3a273527321736372a471a341a031403132a0a940984043a775a390a38493a273a173a073807353714371703132a0 box27686_25_gram803_run0_eq (box27686_25_gram803_run32_eq)

def box27686_25_gram803 : Tree 12 := .close 55 0x21b661a5b162a621b2a8b19861a5a67581a321a3ba93b1939873a27382732173a6539143635282a1537132a0a94097409140b3a8b39843a787a375a390a370a3a273527321736372a471a341a031403132a0a940984043a775a390a38493a273a173a073807353714371703132a0
private theorem box27686_25_gram803_checked : box27686_25_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram801_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram803_run (by decide +kernel)

def box27686_25_gram801 : Tree 12 := .split 39 0xa27387a1ba81a4718471a341a031403132a0a940984084a743a787a375a381a371a390a380a3b193a273a0739143a4714371a341a031703140313270a940b3a843a771a3a3417031403173a1a471 3 7 (9797553156235) box27686_25_gram802 box27686_25_gram803
private theorem box27686_25_gram801_checked : box27686_25_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram801_run box27686_25_gram801_left_eq box27686_25_gram801_right_eq box27686_25_gram802_checked box27686_25_gram803_checked

def box27686_25_gram795 : Tree 12 := .split 15 0x97a3a940a98398408471a341a03181a380a34371a341a03187a182a1a471 1 7 (-104287193690727) box27686_25_gram796 box27686_25_gram801
private theorem box27686_25_gram795_checked : box27686_25_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram794_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram795_run box27686_25_gram795_left_eq box27686_25_gram795_right_eq box27686_25_gram796_checked box27686_25_gram801_checked

private def box27686_25_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram794_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram804_run0 : Option (Grid 12) := box27686_25_gram804_run0Rows.map Grid.ofRows
private theorem box27686_25_gram804_run0_eq : (box27686_25_gram794_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram804_run0 := by decide +kernel

private theorem box27686_25_gram804_run : box27686_25_gram794_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram804_run0 :=
  box27686_25_gram804_run0_eq

def box27686_25_gram804 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram804_checked : box27686_25_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram794_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram804_run (by decide +kernel)

def box27686_25_gram794 : Tree 12 := .split 5 0x84a787a387a1a471a173 1 10 (177254989214291) box27686_25_gram795 box27686_25_gram804
private theorem box27686_25_gram794_checked : box27686_25_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram792_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram794_run box27686_25_gram794_left_eq box27686_25_gram794_right_eq box27686_25_gram795_checked box27686_25_gram804_checked

def box27686_25_gram792 : Tree 12 := .split 4 0x43a771a3a471a351 3 7 (-2370698783749) box27686_25_gram793 box27686_25_gram794
theorem box27686_25_gram792_checked : box27686_25_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram536_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram792_run box27686_25_gram792_left_eq box27686_25_gram792_right_eq box27686_25_gram793_checked box27686_25_gram794_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
